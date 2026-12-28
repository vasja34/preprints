module

public import CycleBirths.Layers

@[expose] public section
noncomputable section
namespace CycleBirths

open Finset

def variation (a : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range j, |a (i+1) - a i|

def increases (a : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range j, max (a (i+1) - a i) 0

theorem variation_telescope (a : ℕ → ℝ) (j : ℕ) :
    variation a j + (a j - a 0) = 2 * increases a j := by
  unfold variation increases
  rw [← Finset.sum_range_sub a j, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (a (i+1) - a i) with h|h
  · rw [abs_of_nonneg h, max_eq_left h]
    ring
  · rw [abs_of_nonpos h, max_eq_right h]
    ring

def column (a c : ℕ → ℝ) (i : ℕ) : ℝ := a i + c 0 - c i

theorem difference_variation (a c : ℕ → ℝ) (j : ℕ) :
    variation (column a c) j ≤ variation a j + variation c j := by
  unfold variation column
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  convert abs_sub (a (i+1) - a i) (c (i+1) - c i) using 2
  ring

theorem endpoint_account (a c : ℕ → ℝ) (j : ℕ) (ha : a 0 = 0) (hc : c j = 0) :
    variation (column a c) j + (a j + c 0) ≤
      2 * (increases a j + (c 0 + increases c j)) := by
  linarith [variation_telescope a j, variation_telescope c j, difference_variation a c j]

theorem weighted_bound {ι : Type*} (s : Finset ι)
    (w life moves price : ι → ℝ) (cost : ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ w i)
    (upper : cost ≤ ∑ i ∈ s, w i * moves i)
    (bound : ∀ i ∈ s, moves i + life i ≤ 2 * price i) :
    cost + ∑ i ∈ s, w i * life i ≤ 2 * ∑ i ∈ s, w i * price i := by
  refine (add_le_add_left upper _).trans ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  calc
    _ = w i * (moves i + life i) := (mul_add _ _ _).symm
    _ ≤ w i * (2 * price i) := mul_le_mul_of_nonneg_left (bound i hi) (nonneg i hi)
    _ = 2 * (w i * price i) := by ring

theorem movement_recovers (f : ℕ → ℝ) (j : ℕ) (hz : f 0 = 0) :
    ∑ i ∈ range j, (f (i+1) - f i) = f j := by
  rw [sum_range_sub, hz, sub_zero]

end CycleBirths
