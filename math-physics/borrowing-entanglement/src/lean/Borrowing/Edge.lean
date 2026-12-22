module

public import Borrowing.Endpoints
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! Signed distance to the nearer end of the half-wave. -/
noncomputable section
namespace Borrowing
open Real Filter
variable {n : ℕ} {t : ℝ}

def edge (n : ℕ) (t : ℝ) := min (t+2) (log n-t)
def ratio (n : ℕ) (t : ℝ) := slope (frequency n) t / wave (frequency n) t

theorem edge_continuous (n : ℕ) : Continuous (edge n) :=
  (continuous_id.add continuous_const).min (continuous_const.sub continuous_id)

theorem edge_avoid (n : ℕ) (b : ℝ) : ∀ᶠ t in cofinite, edge n t ≠ b := by
  filter_upwards [eventually_cofinite_ne (b-2),eventually_cofinite_ne (log n-b)] with t h1 h2
  unfold edge
  rcases le_total (t+2) (log n-t) with h|h
  · rw [min_eq_left h]
    exact fun e => h1 (by linarith)
  rw [min_eq_right h]
  exact fun e => h2 (by linarith)

theorem edge_sine (n : ℕ) (t : ℝ) :
    sin (frequency n*(edge n t)) = sin (frequency n*(t+2)) ∧
      |slope (frequency n) t| = |cos (frequency n*(edge n t))| := by
  unfold edge slope
  rcases le_total (t+2) (log n-t) with h|h
  · rw [min_eq_left h]
    exact ⟨rfl,rfl⟩
  rw [min_eq_right h,show frequency n*(log n-t) = π-frequency n*(t+2) by
    linarith only [freq_end n],sin_pi_sub,cos_pi_sub,abs_neg]
  exact ⟨rfl,rfl⟩

theorem edge_half (n : ℕ) (t : ℝ) : frequency n * edge n t ≤ π/2 := by
  have hl : edge n t ≤ t+2 := min_le_left _ _
  have hr : edge n t ≤ log n-t := min_le_right _ _
  linarith only [freq_end n,mul_le_mul_of_nonneg_left (show 2*edge n t ≤ log n+2 by
    linarith only [hl,hr]) (freq_pos n).le]

theorem edge_value (h : 0 ≤ edge n t) :
    2/π * edge n t ≤ wave (frequency n) t ∧ wave (frequency n) t ≤ edge n t := by
  have ha := freq_pos n
  have ht := mul_nonneg ha.le h
  unfold wave
  rw [← (edge_sine n t).1,le_div_iff₀ ha,div_le_iff₀ ha]
  constructor
  · convert mul_le_sin ht (edge_half n t) using 1
    ring
  simpa only [mul_comm (edge n t)] using sin_le ht

theorem wave_inside (h : 0 < edge n t) : 0 < wave (frequency n) t :=
  lt_of_lt_of_le (by positivity : 0 < 2/π * edge n t) (edge_value h.le).1

theorem cosine_distance {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ π/2) : |cos x| * x ≤ sin x := by
  rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith,hu⟩)]
  rcases hu.eq_or_lt with rfl|h
  · simp
  have hp := cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],h⟩)
  rw [mul_comm,← div_le_div_iff_of_pos_right hp,mul_div_cancel_right₀ _ hp.ne',← tan_eq_sin_div_cos]
  exact le_tan hl h

theorem ratio_size (h : 0 < edge n t) : |ratio n t| * edge n t ≤ 1 := by
  have ha := freq_pos n
  have hw := wave_inside h
  rw [ratio,abs_div,abs_of_pos hw,div_mul_eq_mul_div,div_le_one hw,(edge_sine n t).2,
    wave,le_div_iff₀ ha,← (edge_sine n t).1]
  convert cosine_distance (mul_nonneg ha.le h.le) (edge_half n t) using 1
  ring

theorem wave_slope {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (wave a) (slope a t) t := by
  have h := (((hasDerivAt_id' t).add_const 2).const_mul a).sin.div_const a
  unfold wave slope
  simpa only [mul_one,mul_div_cancel_right₀ _ ha.ne'] using h

theorem ratio_slope (h : 0 < edge n t) :
    HasDerivAt (ratio n) (-1/wave (frequency n) t ^ 2) t := by
  let a := frequency n
  have ha := freq_pos n
  have hd : HasDerivAt (slope a) (-sin (a*(t+2))*a) t := by
    unfold slope
    simpa only [mul_one] using (((hasDerivAt_id' t).add_const 2).const_mul a).cos
  have he := hd.div (wave_slope ha t) (wave_inside h).ne'
  convert he using 1
  · rfl
  congr 1
  dsimp only [slope,wave,a]
  field_simp
  linarith only [sin_sq_add_cos_sq (frequency n*(t+2))]

end Borrowing
