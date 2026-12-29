module

public import FlagResolution.Overlap

/-! # A change of variables on the positive half-line for every arm of the mixture -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Set

def loss (m : ℕ) (s a b c : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator fun t => (m*s/t^2)*(radialWeight (radius m s t)*error m (radius m s t) a b c)

variable {s a b c t : ℝ} {m : ℕ}

theorem scaled (hm : 0 < m) (hs : 0 < s) :
    shift m s (radius m s t) = t-m := by
  unfold shift radius
  field_simp

theorem loss_mean (hm : 0 < m) (hs : 0 < s) (K : Type) [Field K] (a b c : ℝ) :
    (∫ t, loss m s a b c t) = (sampler K hm).mean (.T a b c) - flat Q (.T a b c) := by
  have e : Integrable (fun r => response m r (.T a b c)) radial :=
    (joint hm (.T a b c)).integral_prod_left
  have p : ∀ t ∈ Ioi (0:ℝ), 0 < radius m s t := by
    intro t ht
    have : 0 < t := ht
    unfold radius
    positivity
  have u (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : radius m s (radius m s t) = t := by
    have : 0 < t := ht
    unfold radius
    field_simp
  have inj : InjOn (radius m s) (Ioi 0) := by
    intro x hx y hy h
    exact (u _ hx).symm.trans ((congrArg (radius m s) h).trans (u _ hy))
  have onto : radius m s '' Ioi 0 = Ioi 0 := by
    ext t
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact p x hx,fun ht => ⟨_,p t ht,u t ht⟩⟩
  have d (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (radius m s) (-(m*s/t^2)) (Ioi 0) t := by
    have v : 0 < t := ht
    have der := (hasDerivAt_const t ((m:ℝ)*s)).div (hasDerivAt_id' t) v.ne'
    simp only [zero_mul,zero_sub,mul_one,neg_div] at der
    exact der.hasDerivWithinAt
  have w := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d inj
    (fun r => radialWeight r * error m r a b c)
  rw [onto] at w
  rw [mean,← integral_table,← integral_sub e (clipped_int _),radial_integral,loss,
    integral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ w.symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [abs_neg,abs_of_nonneg (show (0:ℝ) ≤ m*s/t^2 by positivity),smul_eq_mul]

@[fun_prop] theorem measurable_error (m : ℕ) (a b c : ℝ) :
    Measurable (fun r => error m r a b c) := by
  have h : Measurable (fun r => response m r (.T a b c)) :=
    (StronglyMeasurable.integral_prod_right (ν := law m)
      (f := fun r u => value r (.T a b c) u)
      (meas_value measurable_fst measurable_snd _).stronglyMeasurable).measurable
  exact h.sub (((((ramp_meas a).add (ramp_meas b)).add (ramp_meas c)).sub
    measurable_const).max measurable_const)

@[fun_prop] theorem measurable_loss (m : ℕ) (s a b c : ℝ) : Measurable (loss m s a b c) := by
  have l : Measurable (radius m s) := measurable_const.div measurable_id
  exact Measurable.indicator ((measurable_const.div (measurable_id.pow_const 2)).mul
    ((weight_cont.measurable.comp l).mul ((measurable_error _ _ _ _).comp l))) measurableSet_Ioi

end FlagResolution.Phase
