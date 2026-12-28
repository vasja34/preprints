module

public import GaussianGroups.Comparison

@[expose] public section
noncomputable section
namespace GaussianGroups

open MeasureTheory Set

/-- Normal upper tail, parameterized by distance from the threshold. -/
def tail (b : ℝ) := ∫ x in Ioi (0:ℝ), density (b+x)

theorem density_integrable : Integrable density := by
  have h := (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).div_const
    (Real.sqrt (2*Real.pi))
  convert h using 1
  ext x
  unfold density
  ring_nf

theorem density_nonneg (x : ℝ) : 0 ≤ density x := by unfold density; positivity

theorem tail_nonneg (b : ℝ) : 0 ≤ tail b := integral_nonneg fun _ => density_nonneg _

theorem tail_measurable : Measurable tail := by
  have h : Continuous (Function.uncurry (fun b x : ℝ => density (b+x))) := by
    unfold Function.uncurry density; fun_prop
  exact (h.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioi (0:ℝ))) (f := fun b x : ℝ => density (b+x))).measurable

theorem tail_shift (b : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    tail (b+v) ≤ Real.exp (-b*v) * tail b := by
  unfold tail
  rw [← integral_const_mul]
  refine setIntegral_mono_on (density_integrable.comp_add_left _).integrableOn
    (((density_integrable.comp_add_left _).const_mul _).integrableOn) measurableSet_Ioi ?_
  intro x hx
  have hx0 : 0 < x := hx
  unfold density
  rw [← mul_div_assoc,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

theorem tail_reverse {b s : ℝ} (hs : 0 ≤ s) (hb : s ≤ b) :
    Real.exp (b*s/2) * tail b ≤ tail (b-s) := by
  unfold tail
  rw [← integral_const_mul]
  refine setIntegral_mono_on (((density_integrable.comp_add_left _).const_mul _).integrableOn)
    (density_integrable.comp_add_left _).integrableOn measurableSet_Ioi ?_
  intro x hx
  have hx0 : 0 < x := hx
  unfold density
  rw [← mul_div_assoc,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hb hs]

def pairIntegrand (w b k t : ℝ) := density (w-t) * tail (b+k*t)

theorem density_shift (w t : ℝ) :
    density (w-t) ≤ density w * Real.exp (w*t) := by
  unfold density
  rw [div_mul_eq_mul_div,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg t]

theorem pair_integrand_bound {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (w b : ℝ) :
    pairIntegrand w b k t ≤ (density w*tail b)*Real.exp ((w-b*k)*t) := by
  refine (mul_le_mul (density_shift w t) (tail_shift b (mul_nonneg hk ht))
    (tail_nonneg _) (mul_nonneg (density_nonneg _) (Real.exp_pos _).le)).trans_eq ?_
  rw [show (w-b*k)*t = w*t + -b*(k*t) by ring,Real.exp_add]
  ring

/-- Integrability and the actual normal integral inequality at a positive denominator. -/
theorem integrate_pair {w b k : ℝ} (hk : 0 ≤ k) (gap : w < b*k) :
    IntegrableOn (pairIntegrand w b k) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), pairIntegrand w b k t) ≤ density w*tail b/(b*k-w) := by
  let f := pairIntegrand w b k
  have meas : Measurable f := by
    have g : Measurable (fun t : ℝ => tail (b+k*t)) :=
      tail_measurable.comp (by fun_prop : Measurable (fun t : ℝ => b+k*t))
    unfold f pairIntegrand density; fun_prop
  have neg : w-b*k < 0 := sub_neg.mpr gap
  have hi := (integrableOn_exp_mul_Ioi neg 0).const_mul (density w*tail b)
  have hf : IntegrableOn f (Ioi 0) := by
    apply hi.mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f t from
      mul_nonneg (density_nonneg _) (tail_nonneg _))]
    exact pair_integrand_bound hk (le_of_lt ht) w b
  refine ⟨hf, (setIntegral_mono_on hf hi measurableSet_Ioi (fun t ht =>
    pair_integrand_bound hk (le_of_lt ht) w b)).trans_eq ?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi neg,mul_zero,Real.exp_zero]
  rw [show w-b*k = -(b*k-w) by ring, neg_div_neg_eq, mul_one_div]

theorem close_count {n b s p : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (sb : s ≤ b)
    (base : n*tail b = 1) (atLevel : p = tail (b-s)) :
    (1-p)/(n*p) ≤ Real.exp (-(b*s/2)) := by
  have cmp : Real.exp (b*s/2) ≤ n*p := by
    have h := mul_le_mul_of_nonneg_left (tail_reverse hs sb) hn.le
    rwa [← atLevel, mul_left_comm,base,mul_one] at h
  have pos : 0 < n*p := (Real.exp_pos _).trans_le cmp
  have pp : 0 ≤ p := atLevel.symm ▸ tail_nonneg _
  rw [Real.exp_neg, ←one_div]
  exact (div_le_div_of_nonneg_right (sub_le_self 1 pp) pos.le).trans
    (one_div_le_one_div_of_le (Real.exp_pos _) cmp)

theorem far_count {n p : ℝ} (hn : 0 < n) (big : 1/2 ≤ p) (unit : p ≤ 1) :
    (1-p)/(n*p) ≤ 2*(1-p)/n := by
  have hp : 0 < p := by linarith
  rw [div_le_div_iff₀ (by positivity) hn]
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr unit) hn.le)
    (show 0 ≤ 2*p-1 by linarith)]

end GaussianGroups
