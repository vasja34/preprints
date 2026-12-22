module

public import Borrowing.SineLaw
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

/-! Polynomial approximation in the coordinate cos(πx), which is injective on [0,1]. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology intervalIntegral
variable {m : ℕ} {r p : Spectrum m} {w : Sequence} {f g : ℝ → ℝ}

def radial (q : Polynomial ℝ) (x : ℝ) := q.eval (cos (π*x))

def phasePolynomial (q : Polynomial ℝ) (b x : ℝ) := q.eval (coordinate (phase b x))

theorem radial_continuous (q : Polynomial ℝ) : Continuous (radial q) :=
  q.continuous.comp (by fun_prop : Continuous (fun x : ℝ => cos (π*x)))

theorem near_radial (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, |radial q x - f x| < ε := by
  let g := fun t => f (arccos t/π)
  have hc : Continuous g := hf.comp (continuous_arccos.div_const π)
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hc.continuousOn ε hε
  refine ⟨q,fun x hx => ?_⟩
  have h := hq (cos (π*x)) (abs_le.mp (abs_cos_le_one _))
  unfold g at h
  rw [arccos_cos (mul_nonneg pi_pos.le hx.1) (mul_le_of_le_one_right pi_pos.le hx.2),
    mul_div_cancel_left₀ _ pi_ne_zero] at h
  exact h

theorem continuous_integrand (hf : Continuous f) :
    Continuous (fun x => density x*f x) := continuous_density.mul hf

theorem integral_law_add (hf : Continuous f) (hg : Continuous g) :
    integralLaw (fun x => f x+g x) = integralLaw f + integralLaw g := by
  simp only [integralLaw,mul_add]
  exact integral_add ((continuous_integrand hf).intervalIntegrable _ _)
    ((continuous_integrand hg).intervalIntegrable _ _)

theorem polynomial_limits (hg : 0 < gap r p) (h : optimalAt w r p) (q : Polynomial ℝ) :
    Tendsto (fun n => mean (w n) (phasePolynomial q (margin (n+1)))) atTop
      (𝓝 (integralLaw (radial q))) := by
  induction q using Polynomial.induction_on' with
  | add q s hq hs =>
    have he : radial (q+s) = fun x => radial q x+radial s x := by
      funext x; simp [radial]
    rw [he,integral_law_add (radial_continuous _) (radial_continuous _)]
    simpa only [phasePolynomial,mean,Polynomial.eval_add,mul_add,sum_add_distrib] using hq.add hs
  | monomial k a =>
    have hh := (cosine_limits hg h k).const_mul a
    have he : integralLaw (radial (Polynomial.monomial k a)) = a*cosineMoment k := by
      simp only [integralLaw,radial,cosineMoment,Polynomial.eval_monomial]
      rw [← integral_const_mul]
      exact integral_congr fun x _ => by ring
    rw [he]
    simpa only [phasePolynomial,trigMoment,mean,Polynomial.eval_monomial,
      mul_sum,mul_left_comm a] using hh

theorem integral_law_bound (hf : Continuous f) (hg : Continuous g) (ε : ℝ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x-g x| ≤ ε) :
    |integralLaw f-integralLaw g| ≤ ε := by
  have bound {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
      (hh : ∀ x ∈ Set.Icc (0:ℝ) 1, u x-v x ≤ ε) : integralLaw u-integralLaw v ≤ ε := by
    unfold integralLaw
    have ha := (continuous_integrand hu).intervalIntegrable (μ:=MeasureTheory.volume) 0 1
    have hb := (continuous_integrand hv).intervalIntegrable (μ:=MeasureTheory.volume) 0 1
    have he : Continuous (fun x => ε*density x) := continuous_const.mul continuous_density
    rw [← integral_sub ha hb]
    have hc := integral_mono_on zero_le_one (ha.sub hb) (he.intervalIntegrable 0 1)
      (fun x hx => show density x*u x-density x*v x ≤ ε*density x by
        rw [← mul_sub,mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hh x hx) (by unfold density; positivity))
    rw [integral_const_mul,total_density,mul_one] at hc
    exact hc
  apply abs_sub_le_iff.mpr
  exact ⟨bound hf hg fun x hx => (abs_sub_le_iff.mp (h x hx)).1,
    bound hg hf fun x hx => (abs_sub_le_iff.mp (h x hx)).2⟩

end Borrowing
