module

public import SmithLayers.SplitMeasure
public import SmithLayers.Transport

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

/-! The two-mark formula in all finite arities, with no continuity
assumption beyond the scaled lattice already in the presentation. -/

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {A B C E I : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq I]
  {J : Matrix E A ℤ} {K : Matrix E B ℤ} {π : Matrix C E ℤ} {q : B → ℤ}

omit [Fintype A] [Fintype B] [Fintype E] [Fintype I] [DecidableEq A] [DecidableEq B]
    [DecidableEq E] in
theorem pair_cast (R : Type) [CommRing R] :
    intMatrixCast R (pairMap I J K) = pairMap I (intMatrixCast R J) (intMatrixCast R K) := by
  rw [pairMap, cast_cols, cast_amp, cast_amp]
  rfl

theorem mass_split (S T : D.q.M.Sub I)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    dim D.q.M ((pairInput A B S T).map (intMatrixCast ℚ (pairMap I J K))) =
      Fintype.card A * dim D.q.M S +
        ∑ b, toll D.q.M.toMeasuredSubmoduleSystem S T ⊥ (q b : ℚ) := by
  have a := g.cast ℚ
  rw [cast_product] at a
  rw [pair_cast, dim, ← copies_bot, split_size _ S T _ (j.cast ℚ) (k.cast ℚ) a]
  rfl

include h

theorem local_split (S T : D.q.M.Sub I) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    (D.T p).rel ((D.sp p (pairInput A B S T)).map (pairMap I J K)) (floorAt D p (I × E) n) =
      Fintype.card A * (n * dim D.q.M S) +
        ∑ b, toll (D.T p).toMeasuredSubmoduleSystem (D.sp p S) (D.sp p T) (floorAt D p I n) (q b) := by
  rw [pairInput, (h.places p).direct, sp_copies h, sp_copies h, floors h p]
  exact (split_size (D.T p).toMeasuredSubmoduleSystem _ _ _ j k g).trans
    (by rw [above h p])

theorem residue_split (S T : D.q.M.Sub I)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    dim (D.special p).M ((D.red p (pairInput A B S T)).map
      (intMatrixCast (AlgebraicClosureZMod p) (pairMap I J K))) =
      Fintype.card A * dim D.q.M S + ∑ b, toll (D.special p).M.toMeasuredSubmoduleSystem
        (D.red p S) (D.red p T) ⊥ (q b : AlgebraicClosureZMod p) := by
  let L := AlgebraicClosureZMod p
  have a := g.cast L
  rw [cast_product] at a
  rw [pairInput, (h.reductions p).direct, red_copies h, red_copies h, pair_cast, dim, ← copies_bot]
  exact (split_size (D.special p).M.toMeasuredSubmoduleSystem (D.red p S) (D.red p T)
    ⊥ (j.cast L) (k.cast L) a).trans (by rw [← reduction_dim h p S]; rfl)

/-- Both lengths on the left of the interval decomposition are finite. -/
theorem cost_finite {U V : Type} [Fintype U] [Fintype V]
    (B : Matrix V U ℤ) (S : D.q.M.Sub U) (n : ℕ) :
    cost D p n B S ≠ ∞ ∧ (D.T p).rel ((D.sp p S).map B) (floorAt D p V n) ≠ ∞ := by
  rw [← ENNReal.add_ne_top, balance h]
  exact dim_times _ _

theorem split_sum (S T : D.q.M.Sub I) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    cost D p n (pairMap I J K) (pairInput A B S T) =
      ∑ b, slot D p S T n (q b) := by
  apply (ENNReal.add_left_inj (cost_finite h p (pairMap I J K) (pairInput A B S T) n).2).mp
  rw [balance h, mass_split S T j k g, local_split h p S T n j k g,
    mul_add, mul_left_comm (n : ℝ≥0∞) (Fintype.card A : ℝ≥0∞),
    add_left_comm (∑ b, slot D p S T n (q b)), ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun b _ => (slot_balance h p S T n (q b)).symm))

omit h [DecidableEq B] [DecidableEq I] in
theorem slots (S T : D.q.M.Sub I) (n : ℕ) (q : B → ℤ) :
    ∑ b, slot D p S T n (q b) =
      (∑ b with q b ≠ 0, profile D p S T (min n (padicValInt p.val (q b)))) +
      (↑(Fintype.card B - (Finset.univ.filter (fun b => q b ≠ 0)).card) : ℝ≥0∞) *
        (profile D p S T n - n * dim D.q.M (S ⊓ T)) := by
  let u := Finset.univ.filter (fun b => q b ≠ 0)
  have c : (Finset.univ.filter (fun b => ¬ q b ≠ 0)).card = Fintype.card B - u.card := by
    have a := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun b => q b ≠ 0)
    rw [Finset.card_univ] at a
    unfold u
    omega
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun b => q b ≠ 0)]
  congr 1
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [slot, ite_eq_right (Finset.mem_filter.mp hb).2]
  · rw [Finset.sum_congr (s₂ := Finset.univ.filter (fun b => ¬ q b ≠ 0)) rfl
      (g := fun _ => profile D p S T n - n * dim D.q.M (S ⊓ T))
      (fun b hb => by rw [slot, ite_eq_left (not_not.mp (Finset.mem_filter.mp hb).2)]),
      Finset.sum_const, nsmul_eq_mul, c]

/-- Theorem 7.3. The numbers q are indexed by all b input columns of K.
The unused positions are counted separately even when the list is empty. -/
theorem two_marks (S T : D.q.M.Sub I) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    cost D p n (pairMap I J K) (pairInput A B S T) =
      (∑ b with q b ≠ 0, profile D p S T (min n (padicValInt p.val (q b)))) +
      (↑(Fintype.card B - (Finset.univ.filter (fun b => q b ≠ 0)).card) : ℝ≥0∞) *
        (profile D p S T n - n * dim D.q.M (S ⊓ T)) :=
  (split_sum h p S T n j k g).trans (slots p S T n q)

theorem two_marks_limit (S T : D.q.M.Sub I)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    full D p (pairMap I J K) (pairInput A B S T) =
      ⨆ n : ℕ, ((∑ b with q b ≠ 0, profile D p S T (min n (padicValInt p.val (q b)))) +
        (↑(Fintype.card B - (Finset.univ.filter (fun b => q b ≠ 0)).card) : ℝ≥0∞) *
          (profile D p S T n - n * dim D.q.M (S ⊓ T))) := by
  rw [full_limit h]
  exact iSup_congr fun n => two_marks h p S T n j k g

end SmithLayers.Measure
