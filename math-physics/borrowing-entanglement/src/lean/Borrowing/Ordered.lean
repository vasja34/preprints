module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Ordered matching of nonnegative amplitudes. -/
noncomputable section
namespace Borrowing
open Finset

variable {ι : Type*} [LinearOrder ι]

/-- Summation by parts on a finite linear order. -/
theorem weighted_prefix (s : Finset ι) (z a : ι → ℝ)
    (ha : Antitone a) (ha0 : ∀ i ∈ s, 0 ≤ a i)
    (hz : ∀ i ∈ s, 0 ≤ ∑ k ∈ s with k ≤ i, z k) :
    0 ≤ ∑ i ∈ s, a i * z i := by
  induction s using Finset.induction_on_max generalizing a with
  | empty => simp
  | insert i s hi ih =>
    have hnot : i ∉ s := fun h => lt_irrefl i (hi i h)
    have full := hz i (mem_insert_self i s)
    have hf : (insert i s).filter (· ≤ i) = insert i s := by
      apply filter_true_of_mem
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact le_rfl
      · exact (hi j h).le
    rw [hf, sum_insert hnot] at full
    have prev := ih (fun j => a j - a i)
      (fun _ _ h => sub_le_sub (ha h) le_rfl)
      (fun j hj => sub_nonneg.mpr (ha (hi j hj).le)) (by
        intro j hj
        have h := hz j (mem_insert_of_mem hj)
        simpa only [filter_insert, ite_eq_right (not_le.mpr (hi j hj))] using h)
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at prev
    rw [sum_insert hnot]
    have hi0 := ha0 i (mem_insert_self _ _)
    nlinarith only [prev, mul_nonneg hi0 full]

/-- A fractional matching may leave a row or column partly unused. -/
def Admissible [Fintype ι] (T : ι → ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ (∀ i, ∑ j, T i j ≤ 1) ∧ (∀ j, ∑ i, T i j ≤ 1)

variable [Fintype ι]

/-- The diagonal maximizes all initial rectangle sums at once. -/
theorem rectangle_bound {T : ι → ι → ℝ} (h : Admissible T) (u v : ι) :
    (∑ j with j ≤ v, ∑ i with i ≤ u, T i j) ≤
      ∑ j with j ≤ v, (if j ≤ u then (1 : ℝ) else 0) := by
  rcases le_total v u with hle|hle
  · apply sum_le_sum
    intro j hj
    rw [ite_eq_left ((mem_filter.mp hj).2.trans hle)]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h.1 i j))
      (h.2.2 j)
  · rw [← sum_filter, filter_filter, sum_comm]
    have e : (univ.filter fun j => j ≤ v ∧ j ≤ u) = univ.filter (· ≤ u) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hj => hj.trans hle
    rw [e]
    apply sum_le_sum
    intro i _
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h.1 i j))
      (h.2.1 i)

/-- Optimality against every nonnegative matrix with row and column sums at most one. -/
theorem ordered_matching {a b : ι → ℝ} {T : ι → ι → ℝ}
    (ha : Antitone a) (hb : Antitone b) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ j, 0 ≤ b j)
    (h : Admissible T) :
    (∑ i, ∑ j, a i * b j * T i j) ≤ ∑ i, a i * b i := by
  have hx : ∀ u, (∑ i with i ≤ u, ∑ j, b j * T i j) ≤ ∑ i with i ≤ u, b i := by
    intro u
    have hc := weighted_prefix univ
      (fun j => (if j ≤ u then 1 else 0) - ∑ i with i ≤ u, T i j)
      b hb (fun j _ => hb0 j)
      (fun v _ => by rw [sum_sub_distrib]; exact sub_nonneg.mpr (rectangle_bound h u v))
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, mul_sum] at hc
    rw [sum_comm, sum_filter]
    exact sub_nonneg.mp hc
  have hc := weighted_prefix univ (fun i => b i - ∑ j, b j * T i j)
    a ha (fun i _ => ha0 i)
    (fun u _ => by rw [sum_sub_distrib]; exact sub_nonneg.mpr (hx u))
  simp only [mul_sub, sum_sub_distrib, mul_sum, ← mul_assoc] at hc
  exact sub_nonneg.mp hc

end Borrowing
