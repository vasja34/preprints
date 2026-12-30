import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Observables

open Filter

/-- Growth in units of a second sequence. No proposed value of a limit is an input. -/
def outruns (v q : ℕ → ℝ) :=
  ∀ m : ℝ, 0 < m → ∀ᶠ i in atTop, m*q i < v i

theorem total_test (a v q : ℕ → ℝ) (hq : ∀ i, 1 ≤ q i)
    (low : ∀ i, v i ≤ 2*a i) (high : ∀ i, a i ≤ 3*(1+2*v i)) :
    outruns a q ↔ outruns v q := by
  constructor
  · intro h m hm
    filter_upwards [h (3+6*m) (by positivity)] with i hi
    linarith [high i,hq i]
  · intro h m hm
    filter_upwards [h (2*m) (by positivity)] with i hi
    linarith [low i]

theorem row_bounds (r h A m j : ℝ) (hr : 1 ≤ r) (hh : 0 < h)
    (hj : 0 ≤ j) (hm : m*h ≤ r) (hf : r ≤ 2*h*(j+1))
    (hl : r*(2*j+1) ≤ A) (hu : A ≤ (2*r+1)*(2*m+1)) (m0 : 0 ≤ m) :
    r/h ≤ 2*(A/r) ∧ A/r ≤ 3*(1+2*(r/h)) := by
  have rp : 0 < r := by linarith
  have l : 2*j+1 ≤ A/r := (le_div_iff₀ rp).mpr (by linarith)
  have u : A/r ≤ 3*(2*m+1) := (div_le_iff₀ rp).mpr (by nlinarith)
  have b : m ≤ r/h := (le_div_iff₀ hh).mpr hm
  have d : r/h ≤ 2*(j+1) := (div_le_iff₀ hh).mpr (by linarith)
  constructor <;> linarith

theorem worst_depth (j : ℕ → ℕ) (r k : ℕ → ℝ)
    (hj : ∀ i, 1 ≤ j i) (hk : ∀ i, 0 < k i) :
    (∀ b : ℕ → ℕ, (∀ i, 1 ≤ b i ∧ b i ≤ j i) →
      outruns r (fun i => k i * 9^(b i))) ↔
      outruns r (fun i => k i * 9^(j i)) := by
  constructor
  · exact fun h => h j (fun i => ⟨hj i,le_rfl⟩)
  · intro h b hb m hm
    filter_upwards [h m hm] with i hi
    have p : (9:ℝ)^(b i) ≤ 9^(j i) := pow_le_pow_right₀ (by norm_num) (hb i).2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left p (hk i).le) hm.le) hi

theorem coarse_bound (r : ℝ) (hr : 1 ≤ r) :
    r/9 ≤ r^4*(2*r^2+1)/((2*r^4+1)*(2*r+1)) := by
  have hp : 0 < r := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  have p := pow_le_pow_right₀ hr (show 1 ≤ 6 by decide)
  have f := pow_le_pow_right₀ hr (show 5 ≤ 6 by decide)
  have g := pow_le_pow_right₀ hr (show 2 ≤ 6 by decide)
  nlinarith [pow_nonneg hp.le 4,pow_nonneg hp.le 6]

end Observables
