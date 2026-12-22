module

public import Borrowing.PolynomialLaw

@[expose] public section

/-! Move the test back to normalized log mass, including cells beyond the clip. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {n : ℕ} {x a b δ ε B : ℝ} {f : ℝ → ℝ}

def location (b x : ℝ) := (clip b x+2*b)/(b*(b+4))

theorem location_range (hb : 4 ≤ b) (hx : 0 ≤ x) :
    location b x ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 < b := by linarith
  have h0 : 0 ≤ clip b x := le_min hx (by positivity)
  unfold location
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [show clip b x ≤ b^2+b from min_le_right _ _,hp]

theorem location_eq (hb : 4 ≤ b) (x : ℝ) :
    coordinate (phase b x) = cos (π*location b x) := by
  have hp : 0 < b := by linarith
  have he : phase b x = π*location b x-π/2 := by
    unfold phase location rate
    field_simp
    ring
  rw [he,coordinate,sin_sub_pi_div_two,neg_neg]

theorem location_near (hb : 4 ≤ b) (hx : 0 ≤ x) (hc : x ≤ b^2+b) :
    |location b x-x/b^2| ≤ 2/b := by
  have hp : 0 < b := by linarith
  unfold location clip
  rw [min_eq_left hc]
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith

theorem cell_estimate (hf : ∀ x, |f x| ≤ B)
    (hδ : ∀ x ∈ Set.Icc (0:ℝ) 2, ∀ y ∈ Set.Icc (0:ℝ) 2, |x-y| < δ → |f x-f y| < ε)
    (hε : 0 < ε) (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n) (hd : 2/b < δ)
    (ha : 0 ≤ a) (hx : 0 ≤ -log a) :
    a*|f (location b (-log a))-f (-log a/b^2)| ≤ a*ε + (96*B/b)/n := by
  have hB := (abs_nonneg _).trans (hf 0)
  have hp : 0 < b := by linarith
  by_cases hc : -log a ≤ b^2+b
  · obtain ⟨ht,hu⟩ := location_range hb hx
    have hv : -log a/b^2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left
      (hδ _ ⟨ht,hu.trans (by norm_num)⟩ _ ⟨by positivity,hv⟩
        ((location_near hb hx hc).trans_lt hd)).le ha).trans (le_add_of_nonneg_right (by positivity))
  have ht := tiny_mass hb hn hl ha (by linarith)
  have hu : a*b ≤ 48/n := by
    apply le_trans _ ht
    exact mul_le_mul_of_nonneg_left (by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ b) (by decide : 1 ≤ 3)) ha
  have hd' : |f (location b (-log a))-f (-log a/b^2)| ≤ 2*B := by
    linarith only [(abs_sub _ _).trans (add_le_add (hf (location b (-log a))) (hf (-log a/b^2)))]
  apply (mul_le_mul_of_nonneg_left hd' ha).trans
  apply le_add_of_nonneg_of_le (by positivity)
  rw [div_right_comm,le_div_iff₀ hp]
  rw [div_eq_mul_inv] at hu ⊢
  linarith only [mul_le_mul_of_nonneg_right hu hB]

end Borrowing
