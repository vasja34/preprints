module

public import Borrowing.Lists
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

/-! A wave scaled to have slope of modulus at most one. -/
noncomputable section
namespace Borrowing
open Real Finset

def wave (a t : ℝ) := sin (a*(t+2))/a
def slope (a t : ℝ) := cos (a*(t+2))
def sample (a x : ℝ) := wave a (log x) / √x
def frequency (n : ℕ) := π / (log n + 2)
def raw (n : ℕ) (i : Fin n) := sample (frequency n) (i.val+1)

variable {a t s u v : ℝ}

theorem wave_diff (ha : 0 < a) (t s : ℝ) :
    |wave a t - wave a s| ≤ |t - s| := by
  have h := abs_sin_sub_sin_le (a*(t+2)) (a*(s+2))
  rw [← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos ha] at h
  unfold wave
  rw [← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha, mul_comm _ a]
  exact h

theorem wave_nonneg (ha : 0 < a) (ht : 0 ≤ t) (hu : a*(t+2) ≤ π) :
    0 ≤ wave a t :=
  div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) hu) ha.le

theorem wave_left (ha : 0 < a) (ht : 0 ≤ t) : wave a t ≤ t+2 := by
  rw [wave, div_le_iff₀ ha, mul_comm _ a]
  exact sin_le (by positivity)

theorem wave_right (ha : 0 < a) (h : a*(s+2) = π) (ht : t ≤ s) :
    wave a t ≤ s-t := by
  have hz : wave a s = 0 := by simp [wave, h]
  simpa [hz, abs_of_nonpos (sub_nonpos.mpr ht)] using
    (le_abs_self _).trans (wave_diff ha t s)

theorem slope_bound (a t : ℝ) : |slope a t| ≤ 1 := abs_cos_le_one _

theorem sin_remainder (u : ℝ) : |sin u - u| ≤ 2*u^2 := by
  by_cases h : |u| ≤ 1
  · rw [abs_sub_comm]
    refine (abs_sub_sin_le _).trans ?_
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg u)
    rw [pow_succ, sq_abs]
    nlinarith
  · have hp := abs_sin_le_abs (x := u)
    have hh : |u| ≤ u^2 := by nlinarith [sq_abs u]
    exact (abs_sub _ _).trans (by linarith)

theorem cos_remainder (u : ℝ) : |cos u - 1| ≤ u^2/2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  linarith [one_sub_sq_div_two_le_cos (x := u)]

theorem translated_wave (ha : 0 < a) (t s : ℝ) :
    |wave a (t+s) - wave a t - slope a t * s| ≤ 3*a*s^2 := by
  have h : a * (wave a (t+s) - wave a t - slope a t * s) =
      sin (a*(t+2))*(cos (a*s)-1) + cos (a*(t+2))*(sin (a*s)-a*s) := by
    unfold wave slope
    rw [show a*(t+s+2) = a*(t+2)+a*s by ring, sin_add]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ ha
  nth_rw 1 [← abs_of_pos ha]
  rw [← abs_mul, h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (abs_sin_le_one (a*(t+2))) (cos_remainder (a*s)) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (abs_cos_le_one (a*(t+2))) (sin_remainder (a*s)) (abs_nonneg _) zero_le_one
  nlinarith only [h₁,h₂,sq_nonneg (a*s)]

/-- Squared heights have a global quadratic Taylor error independent of frequency. -/
theorem translated_square (ha : 0 < a) (t s : ℝ) :
    |wave a (t+s)^2 - (wave a t^2 + 2*wave a t*slope a t*s)| ≤ 7*s^2 := by
  have amp : |wave a t| * a ≤ 1 := by
    nth_rw 2 [← abs_of_pos ha]
    rw [← abs_mul, wave, div_mul_cancel₀ _ ha.ne']
    exact abs_sin_le_one _
  have h := wave_diff ha (t+s) t
  rw [add_sub_cancel_left] at h
  have h1 : (wave a (t+s)-wave a t)^2 ≤ s^2 := sq_le_sq.mpr h
  set f := wave a t
  set g := wave a (t+s)
  rw [show g^2-(f^2+2*f*slope a t*s) =
    (g-f)^2+2*f*(g-f-slope a t*s) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h2 := mul_le_mul_of_nonneg_left (translated_wave ha t s) (show 0 ≤ 2*|f| by positivity)
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_right amp (sq_nonneg s)]

theorem sin_chord (hu : 0 < u) (hv : u ≤ v) (hπ : v ≤ π) :
    sin v * u ≤ sin u * v := by
  have hv0 := hu.trans_le hv
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show v ∈ Set.Icc (0 : ℝ) π from ⟨hv0.le,hπ⟩)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) π from ⟨le_rfl,pi_pos.le⟩)
    (show 0 ≤ u/v from by positivity)
    (sub_nonneg.mpr ((div_le_one hv0).mpr hv)) (by ring)
  simp only [smul_eq_mul, div_mul_cancel₀ _ hv0.ne', mul_zero, add_zero, sin_zero] at h
  rwa [mul_comm, ← div_le_iff₀ hv0, mul_div_right_comm]

/-- The offset two makes the integer samples decreasing from the very first slot. -/
theorem sample_antitone (ha : 0 < a) (hu : 1 ≤ u) (hv : u ≤ v) (hπ : a*(log v+2) ≤ π) :
    sample a v ≤ sample a u := by
  have pu := lt_of_lt_of_le zero_lt_one hu
  have pv := pu.trans_le hv
  have su := sqrt_pos.mpr pu
  have sv := sqrt_pos.mpr pv
  have lu := log_nonneg hu
  have lv := log_le_log pu hv
  have h := sin_chord (show 0 < a*(log u + 2) by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add_left lv _) ha.le) hπ
  have hs : wave a (log v) * (log u + 2) ≤ wave a (log u) * (log v + 2) := by
    unfold wave
    field_simp
    exact le_of_mul_le_mul_left (by linarith only [h]) ha
  have hh := log_le_sub_one_of_pos (div_pos sv su)
  rw [log_div sv.ne' su.ne', log_sqrt pv.le, log_sqrt pu.le] at hh
  have hh' : (log v + 2)*√u ≤ (log u + 2)*√v := by
    have d : (log v - log u + 2)*√u ≤ 2*√v := by
      have := (le_div_iff₀ su).mp (show log v/2-log u/2+1 ≤ √v/√u by linarith only [hh])
      linarith
    nlinarith only [d,mul_le_mul_of_nonneg_left (sqrt_le_sqrt hv) lu]
  have g := wave_nonneg ha lu (le_trans (mul_le_mul_of_nonneg_left (add_le_add_left lv _) ha.le) hπ)
  unfold sample
  rw [div_le_div_iff₀ sv su]
  apply le_of_mul_le_mul_left _ (show 0 < log u + 2 by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hs su.le, mul_le_mul_of_nonneg_left hh' g]

end Borrowing
