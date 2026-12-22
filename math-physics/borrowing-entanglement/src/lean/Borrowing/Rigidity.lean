module

public import Borrowing.Ground

@[expose] public section

/-! Strong two-scale rigidity by smoothing the squared profiles. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Filter Topology
variable {n : ℕ} {h : ℝ} {w : Sequence}

theorem smoothed_limits (hw : ∀ n, Antitone (w n))
    (h2 : Tendsto (fun n => log (n+1:ℕ)*copyError (w n) 2) atTop (𝓝 (π*log 2)))
    (hh : 0 < h) (x : ℝ) :
    Tendsto (fun n => smoothRank h (scaledRank (w n)) x) atTop
      (𝓝 (smoothRank h groundDensity x)) := by
  simp only [smooth_flip,ground_test (fun t => tentKernel h (x-t))]
  have hc : Continuous (fun t => tentKernel h (x-t)) :=
    (kernel_continuous h).comp (continuous_const.sub continuous_id)
  exact rank_test_limit hw h2 hc (fun t => kernel_bound hh (x-t))
    (inv_pos.mpr (tent_positive hh)).le (kernel_movement hh x)

theorem smooth_law (hw : ∀ n, Antitone (w n))
    (h2 : Tendsto (fun n => log (n+1:ℕ)*copyError (w n) 2) atTop (𝓝 (π*log 2))) (hh : 0 < h) :
    Tendsto (fun n => variation (smoothRank h (scaledRank (w n))) (smoothRank h groundDensity))
      atTop (𝓝 0) := by
  apply common_limit (fun n => smooth_integrable (scaled_integrable (w n)) h)
    (fun n => smooth_nonneg (fun _ => sq_nonneg _) hh) (smooth_integrable ground_integrable h)
    (smooth_nonneg (fun x => by rw [← ground_sq]; exact sq_nonneg _) hh)
    _ (smoothed_limits hw h2 hh)
  rw [smooth_total ground_integrable hh,ground_total]
  apply tendsto_const_nhds.congr'
  filter_upwards [log_rank_limit.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  rw [smooth_total (scaled_integrable _) hh,scaled_total _ hn]

theorem variation_law (hw : ∀ n, Antitone (w n))
    (h2 : Tendsto (fun n => log (n+1:ℕ)*copyError (w n) 2) atTop (𝓝 (π*log 2)))
    (h3 : Tendsto (fun n => copyError (w n) 3) atTop (𝓝 0)) :
    Tendsto (fun n => variation (scaledRank (w n)) groundDensity) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := min 1 (ε/60)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha' : a ≤ 1 := min_le_left _ _
  filter_upwards [scaled_shifts hw h2 h3 ha,(smooth_law hw h2 ha).eventually (gt_mem_nhds ha)]
    with n hn ht
  have hi := scaled_integrable (w n)
  have he := smooth_integrable hi a
  have hj := smooth_integrable ground_integrable a
  have h1 : variation (scaledRank (w n)) (smoothRank a (scaledRank (w n))) ≤ 9*a :=
    smoothing_bound hi ha fun t h => by linarith only [hn t,h]
  have h2' : variation (smoothRank a groundDensity) groundDensity ≤ 48*a := by
    rw [variation_symm]
    exact smoothing_bound ground_integrable ha (fun t h =>
      (ground_shift (h.trans ha')).trans (mul_le_mul_of_nonneg_left h (by norm_num)))
  rw [dist_zero_right,norm_eq_abs,abs_of_nonneg (variation_nonneg _ _)]
  linarith only [h1,h2',variation_triangle hi he ground_integrable,
    variation_triangle he hj ground_integrable,ht,ha,show a ≤ ε/60 from min_le_right _ _]

theorem square_root_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2 ≤ |x^2-y^2| := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx hy)]
  conv_lhs => rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _)

theorem strong_integrable (v : Catalyst n) :
    Integrable (fun x => (amplitude v x-ground x)^2) := by
  apply ((scaled_integrable v).sub ground_integrable).abs.mono'
    (((amplitude_measurable v).sub ground_measurable).pow_const (2:ℕ)).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  simp only [norm_eq_abs,abs_of_nonneg (sq_nonneg (amplitude v x-ground x)),Pi.sub_apply,scaledRank,← ground_sq]
  exact square_root_bound (amplitude_nonneg v x) (ground_nonneg x)

theorem two_scale_rigidity (hw : ∀ n, Antitone (w n))
    (h2 : Tendsto (fun n => log (n+1:ℕ)*copyError (w n) 2) atTop (𝓝 (π*log 2)))
    (h3 : Tendsto (fun n => copyError (w n) 3) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (amplitude (w n) x-ground x)^2) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) _ (variation_law hw h2 h3)
  intro n
  refine integral_mono (strong_integrable (w n)) ((scaled_integrable (w n)).sub ground_integrable).abs
    (fun x => ?_)
  simp only [scaledRank,← ground_sq]
  exact square_root_bound (amplitude_nonneg _ _) (ground_nonneg _)

end Borrowing
