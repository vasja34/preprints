module

public import FourChannels.Support

@[expose] public section
noncomputable section

/-! Real inequalities for the entrywise stability estimate. -/

namespace FourChannels
open Quad

def floorScale (d : ℕ) : ℝ := (2 * (d : ℝ))⁻¹

def allowance (d k : ℕ) : ℝ := floorScale d ^ (2*k-1) / 32

def radius (d k : ℕ) (ε : ℝ) : ℝ := 2 * ε / floorScale d ^ (k-1)

def PatternError {W : Type} (U : Table W) (ε : ℝ) : Prop :=
  ∀ x y, Same x y → ‖U x - U y‖ ≤ ε

variable {L s t r ε : ℝ} {k : ℕ}

structure Margins (L r ε : ℝ) (k : ℕ) : Prop where
  positive : 0 < L
  unit : L ≤ 1
  nonneg : 0 ≤ r
  small : r ≤ L^2/16
  gap : r + ε < (L/2)^k
  upper : ε < L^k
  factor : r * L^(k-1) = 2*ε

theorem margins {d : ℕ} (hd : 2 ≤ d) (hk : k = 2 ∨ k = 3)
    (hε : 0 ≤ ε) (hδ : ε ≤ allowance d k) :
    Margins (floorScale d) (radius d k ε) ε k := by
  let L := floorScale d
  have dh : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hl : 0 < L := by unfold L floorScale; positivity
  have hu : L ≤ 1 := by
    unfold L floorScale
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hp : 0 < L ^ k := by positivity
  have hlk : L ^ k ≤ L ^ 2 := pow_le_pow_of_le_one hl.le hu (by omega)
  have e : 32 * ε ≤ L ^ k * L ^ (k-1) := by
    rw [← pow_add, show k + (k-1) = 2*k-1 by omega]
    unfold allowance at hδ
    linarith only [hδ]
  have e' : 32 * ε ≤ L ^ k :=
    e.trans (mul_le_of_le_one_right hp.le (pow_le_one₀ hl.le hu))
  let r := radius d k ε
  have hr : r ≤ L ^ k / 16 := by
    change 2 * ε / L ^ (k-1) ≤ _
    rw [div_le_iff₀ (by positivity)]
    linarith only [e]
  refine ⟨hl,hu,div_nonneg (by positivity) (pow_nonneg hl.le _),
    hr.trans (by linarith only [hlk]),?_,?_,div_mul_cancel₀ _ (by positivity)⟩
  · change r + ε < (L/2)^k
    have h8 : L ^ k / 8 ≤ (L/2)^k := by
      rw [div_pow]
      apply div_le_div_of_nonneg_left hp.le (by positivity)
      rcases hk with rfl | rfl <;> norm_num
    linarith only [hr,h8,e',hp]
  · change ε < L ^ k
    linarith

theorem scale_mul {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) * floorScale d = 1/2 := by
  have h : (d : ℝ) ≠ 0 := by positivity
  unfold floorScale
  field_simp

theorem scale_twice (d : ℕ) : 2 * floorScale d = (d : ℝ)⁻¹ := by
  unfold floorScale
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

theorem Margins.half (h : Margins L r ε k) : r < L/2 := by
  nlinarith [h.positive, h.unit, h.small]

theorem Margins.choinorm (h : Margins L r ε k) : r < (L/2)^2 := by
  nlinarith [h.positive, h.small]

theorem anchor_square (h : Margins L r ε 2) (ht : 2*L ≤ t)
    (he : t*t - t*s ≤ ε) : L ≤ s := by
  have hl := h.positive
  by_contra! hn
  nlinarith [h.upper]

theorem anchor_cube (h : Margins L r ε 3) (hs : 0 ≤ s) (ht : 2*L ≤ t)
    (he : t*t*t - t*s*s ≤ ε) : L ≤ s := by
  have hl := h.positive
  by_contra! hn
  have v : L^2 ≤ t*t-s*s := by nlinarith
  have aux := mul_le_mul ht v (sq_nonneg L) (by linarith)
  nlinarith [h.upper]

/-- The two closed discs are separated by the positive real anchor. -/
theorem dichotomy {x : ℂ} (hs : L ≤ s) (hl : 0 < L)
    (he : 2 * ‖x * x - x * s‖ ≤ r * L) :
    ‖x‖ ≤ r ∨ ‖x - s‖ ≤ r := by
  rw [← mul_sub, norm_mul] at he
  have h : L ≤ ‖x‖ + ‖x - s‖ := by
    calc
      L ≤ s := hs
      _ = ‖(s : ℂ) - 0‖ := by rw [sub_zero, Complex.norm_of_nonneg (hl.le.trans hs)]
      _ ≤ ‖x‖ + ‖x - s‖ := by
        simpa using norm_sub_le x (x-(s : ℂ))
  by_contra! hv
  rcases le_total (L/2) ‖x‖ with hx | hx
  · nlinarith [mul_lt_mul_of_pos_right hv.2 hl, mul_le_mul_of_nonneg_right hx (norm_nonneg (x-s))]
  · have f : L/2 ≤ ‖x - s‖ := by linarith
    nlinarith [mul_lt_mul_of_pos_right hv.1 hl, mul_le_mul_of_nonneg_left f (norm_nonneg x)]

end FourChannels
