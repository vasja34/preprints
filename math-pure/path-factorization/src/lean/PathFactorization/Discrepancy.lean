module

public import PathFactorization.Times
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Detecting a single discrepant pair of letters costs at least two singleton cells. -/
@[expose] public section
noncomputable section
namespace PathFactorization.Information
open Finset
open scoped Classical

variable {X : Type} [Fintype X] (P B : Setoid X)

theorem cost_nonneg (i : X) : 0 ≤ cost P B i := by
  apply sub_nonneg.mpr
  apply Real.log_le_log (positive _ _)
  unfold count
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun _ h => in_fibre.mpr (in_fibre.mp h).2

theorem given_nonneg : 0 ≤ given P B :=
  div_nonneg (sum_nonneg fun _ _ => cost_nonneg _ _ _) (by positivity)

theorem given_zero {P B : Setoid X} (h : B ≤ P) : given P B = 0 := by
  simp [given,cost,inf_eq_right.mpr h]

theorem gap_block {i j : X} (h : B i j) (h' : ¬P i j) :
    Real.log 2 ≤ ∑ x ∈ fibre (P ⊓ B) i, cost P B x := by
  let s := fibre (P ⊓ B) i
  have he : (∑ x ∈ s, cost P B x) = (s.card:ℝ) * cost P B i := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun x hx => ?_
    have hh : (P ⊓ B : Setoid X) i x := in_fibre.mp hx
    rw [cost,cost,same_count hh,same_count (show B i x from hh.2)]
  have hp : 0 < (s.card:ℝ) := positive (P ⊓ B) i
  have hc : s.card + 1 ≤ (fibre B i).card := by
    have hn : j ∉ s := fun hj => h' (in_fibre.mp hj).1
    rw [← card_insert_of_notMem hn]
    exact card_le_card (insert_subset (in_fibre.mpr h)
      (fun _ hx => in_fibre.mpr (in_fibre.mp hx).2))
  have h₁ := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / (s.card:ℝ) by
    linarith [show 0 ≤ (1:ℝ)/s.card by positivity]) s.card
  rw [mul_one_div,div_self hp.ne',one_add_one_eq_two] at h₁
  have h₂ := Real.log_le_log (by norm_num) h₁
  rw [Real.log_pow] at h₂
  have h₃ : 1 + 1/(s.card:ℝ) ≤ count B i / (s.card:ℝ) := by
    rw [le_div_iff₀ hp,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    unfold count
    exact_mod_cast hc
  have ht := Real.log_le_log (by positivity) h₃
  rw [Real.log_div (positive B i).ne' hp.ne'] at ht
  rw [he]
  exact h₂.trans (mul_le_mul_of_nonneg_left ht hp.le)

def minimum (n : ℕ) : ℝ := 2 * Real.log 2 / n

theorem minimum_pos {n : ℕ} (h : 0 < n) : 0 < minimum n :=
  div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by positivity)

theorem split_cost {i j : X} (h : B i j) (h' : ¬P i j) :
    minimum (Fintype.card X) ≤ given P B := by
  have hd : Disjoint (fibre (P ⊓ B) i) (fibre (P ⊓ B) j) := by
    exact disjoint_left.mpr fun _ hi hj => h' (P.trans (in_fibre.mp hi).1
      (P.symm (in_fibre.mp hj).1))
  have ht := add_le_add (gap_block P B h h') (gap_block P B (B.symm h) (fun he => h' (P.symm he)))
  rw [← sum_union hd,← two_mul] at ht
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact ht.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => cost_nonneg _ _ _)

theorem full_entropy [Nonempty X] :
    given (⊥ : Setoid X) ⊤ = Real.log (Fintype.card X) := by
  have h₁ (i : X) : fibre ⊥ i = {i} := by ext j; simp [eq_comm]
  have h₂ (i : X) : fibre ⊤ i = univ := by ext j; simp
  have hp : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [given,cost,count,h₁,h₂, mul_div_cancel_left₀ _ hp]

end PathFactorization.Information
