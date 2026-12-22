module

public import UnaryHeights.Finite.Layers

@[expose] public section

/-! A last-coordinate test with just one residue layer as an actual signed word. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open IntegralRealization RankComparison MarkedSystem.LocalCore Matrix
open scoped ENNReal

variable {i j : Type} [Fintype i] [Fintype j]

namespace FirstDepth

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {k : ℕ}

def projection (q : Probe) : Unary :=
  .add (sndZ q.vars Unit) (.seed 1 q.term) (.move 1 (.base Unit))

theorem whole (q : Probe) : Whole (projection q) :=
  .add _ (.seed _ _) (by simpa only [Int.cast_one] using
    (Whole.move 1 (Whole.base Unit)))

theorem measured (C : ArithmeticGaussianGeometry) (l : Nat.Primes) (q : Probe) :
    RankComparison.read C l q = (projection q).height C l + 1 := by
  let T := place C l
  let V := T.scale 1 (T.o.pow Unit)
  let I := (C.realize l (ev C q.term)).map (sndZ q.vars Unit)
  have e : (projection q).run C l = I ⊔ V := by
    simp only [projection, Word.run, MinimalSystems.trunc, subInProof, Nat.cast_one, Rat.cast_one,
      sub_direct_sum_submodules, sup_assoc]
    rw [sup_eq_right.mpr (integral_image T (sndZ q.vars Unit) 1)]
  have u := (projection q).lat C l
  have ht : T.toLatticeSystem.logIndex V = -1 := by
    have g : T.toLatticeSystem.logIndex (T.o.pow Unit) = 0 := sub_self _
    unfold V
    rw [integral_identity_identity_range_gt_rel _ (T.pow_mem Unit), g, Fintype.card_unit,
      Nat.cast_one, mul_one, zero_sub]
  have r := rel_identity_unit_translation u (h_s_tendsto_mem 1 (T.pow_mem Unit))
  change (T.rel ((projection q).run C l) V).toReal =
    T.toLatticeSystem.logIndex ((projection q).run C l ⊔ V) - T.toLatticeSystem.logIndex V at r
  rw [e, T.rel_identity, sup_assoc, sup_idem, ht, sub_neg_eq_add] at r
  rw [RankComparison.read, IntegralRealization.localRank, ArithmeticGaussianGeometry.realize_top,
    Word.height, e]
  exact r

def question (q : Probe) (r : ℚ) : Unary := .move (r-1) (projection q)

theorem yes (C : ArithmeticGaussianGeometry) (l : Nat.Primes) (q : Probe) (r : ℚ) :
    0 < (question q r).height C l ↔ (r : ℝ) < RankComparison.read C l q := by
  rw [question, Word.offset, Fintype.card_unit, Nat.cast_one, mul_one, Rat.cast_sub,
    Rat.cast_one, measured]
  constructor <;> intro <;> linarith

def schedule (L : List Probe) (k : ℕ) : List (Probe × ℕ) := L ×ˢ List.range (k+1)

def Sends (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (L : List Probe) (k : ℕ) :=
  ∀ s ∈ schedule L k, 0 < (question s.1 (s.2 / (k : ℚ))).height A p →
    0 < (question s.1 (s.2 / (k : ℚ))).height B p

theorem ticks {L : List Probe} {q : Probe} {j : ℕ} :
    (q,j) ∈ schedule L k ↔ q ∈ L ∧ j ≤ k := by
  simp [schedule]

theorem cost (L : List Probe) (k : ℕ) :
    (schedule L k).length = L.length * (k+1) := by simp [schedule, List.length_product]

theorem transfer {L : List Probe} (s : Sends A B p L k) (q : Probe) (h : q ∈ L)
    (j : ℕ) (d : j ≤ k) (a : j / (k : ℝ) < RankComparison.read A p q) :
    j / (k : ℝ) < RankComparison.read B p q := by
  have g := s (q,j) (ticks.mpr ⟨h,d⟩)
  simp only [yes, Rat.cast_div, Rat.cast_natCast] at g
  exact g a

theorem single {L : List Probe} (hk : 0 < k) (s : Sends A B p L k)
    (q : Probe) (h : q ∈ L) :
    RankComparison.read A p q - RankComparison.read B p q ≤ 1 / (k : ℝ) := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  let y := RankComparison.read B p q
  let j := ⌈y * k⌉₊
  have r : y ∈ Set.Icc (0 : ℝ) 1 := RankComparison.bounded B p q
  have m : y * k ≤ (j : ℝ) := Nat.le_ceil _
  have n : (j : ℝ) < y * k + 1 := Nat.ceil_lt_add_one (mul_nonneg r.1 pos.le)
  have u : j ≤ k := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right r.2 pos.le)
  by_contra! g
  have a := (div_lt_iff₀ pos).mp g
  have t : (j : ℝ) / k < RankComparison.read A p q :=
    (div_lt_iff₀ pos).mpr (by dsimp [y] at n; linarith)
  exact (transfer s q h j u t).not_ge ((le_div_iff₀ pos).mpr m)

def total (C : ArithmeticGaussianGeometry) (l : Nat.Primes) (L : List Probe) :=
  (L.map (RankComparison.read C l)).sum

theorem summed {L : List Probe} (hk : 0 < k) (s : Sends A B p L k)
    (S : List Probe) (e : S ⊆ L) :
    total A p S - total B p S ≤ (S.length : ℝ) / k := by
  unfold total
  induction S with
  | nil => simp
  | cons q S ih =>
    have r := single hk s q (e List.mem_cons_self)
    have t := ih (fun _ u => e (List.mem_cons_of_mem _ u))
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.length_cons,
      Nat.cast_succ, add_div]
    linarith

end FirstDepth

end HeightTest
