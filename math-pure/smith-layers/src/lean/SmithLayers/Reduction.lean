module

public import SmithLayers.Graph

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {A B C E I : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq I]
  {J : Matrix E A ℤ} {K : Matrix E B ℤ} {π : Matrix C E ℤ} {q : B → ℤ}

def zeros (q : B → ℤ) : ℕ := (Finset.univ.filter (fun b => q b = 0)).card

def drops (p : Nat.Primes) (q : B → ℤ) : ℕ :=
  (Finset.univ.filter (fun b => (p.val : ℤ) ∣ q b)).card

omit [DecidableEq B] in
theorem lost {L : Type} [Field L] (M : FiniteMassSubmoduleSystem.{0} L)
    (S T : M.Sub I) (a : B → L) (Z : B → Prop) [DecidablePred Z]
    (z : ∀ b, a b = 0 ↔ Z b) :
    (∑ b, toll M.toMeasuredSubmoduleSystem S T ⊥ (a b)) +
      (Finset.univ.filter Z).card * dim M (S ⊓ T) = Fintype.card B * dim M T := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro b _
  split
  · rw [(z b).mpr ‹_›, inf_comm S, toll_field_zero]
  · rw [toll_field _ _ _ _ (mt (z b).mp ‹_›), add_zero]

theorem rational_rank (S T : D.q.M.Sub I)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    dim D.q.M ((pairInput A B S T).map (intMatrixCast ℚ (pairMap I J K))) +
      zeros q * dim D.q.M (S ⊓ T) =
      Fintype.card A * dim D.q.M S + Fintype.card B * dim D.q.M T := by
  rw [mass_split S T j k g, add_assoc]
  exact congrArg (_ + ·) (lost D.q.M S T (fun b => (q b : ℚ)) (fun b => q b = 0)
    (fun b => Int.cast_eq_zero))

include h

theorem special_rank (S T : D.q.M.Sub I)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    dim (D.special p).M ((D.red p (pairInput A B S T)).map
      (intMatrixCast (AlgebraicClosureZMod p) (pairMap I J K))) +
      drops p q * dim (D.special p).M (D.red p S ⊓ D.red p T) =
      Fintype.card A * dim D.q.M S + Fintype.card B * dim D.q.M T := by
  rw [residue_split h p S T j k g, add_assoc]
  have a := lost (D.special p).M (D.red p S) (D.red p T)
    (fun b => (q b : AlgebraicClosureZMod p)) (fun b => (p.val : ℤ) ∣ q b)
    (fun b => CharP.intCast_eq_zero_iff _ p.val _)
  rw [reduction_dim h p T] at a
  exact congrArg (_ + ·) a

/-- The correction in the residue fibre uses the intersection *after*
reduction. The one for a rational zero column uses the original intersection. -/
theorem two_marks_gap (S T : D.q.M.Sub I)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    gap D p (pairMap I J K) (pairInput A B S T) + zeros q * dim D.q.M (S ⊓ T) =
      drops p q * dim (D.special p).M (D.red p S ⊓ D.red p T) := by
  apply (ENNReal.add_right_inj (dim_finite (D.special p).M
    ((D.red p (pairInput A B S T)).map (intMatrixCast _ (pairMap I J K))))).mp
  rw [← add_assoc, add_comm _ (gap _ _ _ _), gap_balance h, rational_rank S T j k g,
    special_rank h p S T j k g]

end SmithLayers.Measure
