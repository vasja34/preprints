module

public import Borrowing.SmallShifts
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! Rescale log rank without loss of mass. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Filter Topology
variable {n : ℕ} {w : Sequence} {L : ℝ}

def amplitude (v : Catalyst n) (x : ℝ) := √(log n)*logLift v (log n*x)
def scaledRank (v : Catalyst n) (x : ℝ) := amplitude v x ^ 2

theorem amplitude_nonneg (v : Catalyst n) (x : ℝ) : 0 ≤ amplitude v x :=
  mul_nonneg (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) (step_nonneg v.nonneg _))

theorem amplitude_measurable (v : Catalyst n) : Measurable (amplitude v) :=
  measurable_const.mul ((lift_measurable v).comp (measurable_const.mul measurable_id))

theorem scaled_at (v : Catalyst n) (x : ℝ) :
    scaledRank v x = log n*rankDensity v (log n*x) := by
  rw [scaledRank,amplitude,mul_pow,sq_sqrt (log_natCast_nonneg _)]
  rfl

theorem scaled_integrable (v : Catalyst n) : Integrable (scaledRank v) := by
  rw [funext (scaled_at v)]
  rcases (log_natCast_nonneg n).eq_or_lt with hl|hl
  · simp [← hl]
  exact ((lift_integrable v).comp_mul_left' hl.ne').const_mul _

theorem rescale_integral (f : ℝ → ℝ) (hl : 0 < L) :
    (∫ x, L*f (L*x)) = ∫ x, f x := by
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hl),
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]

theorem scaled_total (v : Catalyst n) (hl : 0 < log n) : (∫ x, scaledRank v x) = 1 := by
  rw [funext (scaled_at v),rescale_integral _ hl]
  exact (lift_total v).trans v.unit

theorem scaled_oscillation (v : Catalyst n) (hl : 0 < log n) (t : ℝ) :
    shiftVariation (scaledRank v) t = shiftVariation (rankDensity v) (log n*t) := by
  unfold shiftVariation
  simp only [scaled_at,← mul_sub,abs_mul,abs_of_pos hl]
  simpa only [← mul_sub] using
    rescale_integral (fun x => |rankDensity v x-rankDensity v (x-log n*t)|) hl

theorem scaled_shifts (hw : ∀ n, Antitone (w n))
    (h2 : Tendsto (fun n => log (n+1:ℕ)*copyError (w n) 2) atTop (𝓝 (π*log 2)))
    (h3 : Tendsto (fun n => copyError (w n) 3) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ,
      shiftVariation (scaledRank (w n)) t ≤ 8*|t|+ε := by
  filter_upwards [long_steps hw h2 h3 he,
    log_rank_limit.eventually (eventually_gt_atTop (0:ℝ))] with n hn hl
  intro t
  rw [scaled_oscillation (w n) hl]
  have ht := hn |t| (abs_nonneg _)
  rcases le_total 0 t with hp|hp
  · rw [abs_of_nonneg hp] at ht ⊢
    exact ht
  rw [abs_of_nonpos hp,mul_neg,oscillation_even] at ht
  rwa [abs_of_nonpos hp]

end Borrowing
