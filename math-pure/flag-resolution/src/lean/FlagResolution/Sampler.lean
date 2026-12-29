module

public import FlagResolution.TentMean
public import FlagResolution.IntegralTable
public import FlagResolution.LowerLimit
public import Mathlib.MeasureTheory.Integral.Prod

/-! # One probability law for all real queries with exact singles and pairs -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Scores

variable {m : ℕ} (hm : 0 < m)
include hm in
theorem joint (i : Query) : Integrable (fun w : ℝ × Space m => value w.1 i w.2)
    (radial.prod (law m)) :=
  unit_int (meas_value measurable_fst measurable_snd i).aemeasurable
    (fun _ => value_unit hm _ _ _)

variable (K : Type) [Field K]

def sampler (K : Type) [Field K] (h : 0 < m) : Law where
  Ω := ℝ × Space m
  μ := radial.prod (law m)
  run w := Poly.draw K (Nat.mul_pos (by decide : 0 < 2) h) (train w.1 w.2)
  size := by simp_rw [Poly.draw_dim]; exact measurable_const
  records i := by simp_rw [Poly.read]; exact joint h i

theorem dimension (w : (sampler K hm).Ω) : ((sampler K hm).run w).dim = 2*m :=
  by simp [sampler,Poly.draw_dim]

theorem mean (i : Query) :
    (sampler K hm).mean i = ∫ r, response m r i ∂radial := by
  simp only [Law.mean,sampler,Poly.read]
  exact integral_prod _ (joint hm i)

theorem shorter_exact (i : Query) (h : shorter i) :
    (sampler K hm).mean i = flat Q i := by
  rw [mean,← radial_mean]
  exact integral_congr_ae (radial_ae.mono (fun _ hr => short hr hm i (by cases i <;> exact h)))

theorem triple (div : 3 ∣ m) (a b c : ℝ) :
    0 ≤ (sampler K hm).mean (.T a b c) - flat Q (.T a b c) ∧
    (sampler K hm).mean (.T a b c) - flat Q (.T a b c) ≤ peak/(3*((m:ℝ)^2-4)) := by
  have f : Integrable (fun r => response m r (.T a b c)) radial := (joint hm (.T a b c)).integral_prod_left
  have e : Integrable (fun r => error m r a b c) radial :=
    f.sub (clipped_int _)
  have v : 2 < (m:ℝ) := by exact_mod_cast (by omega : 2 < m)
  rw [mean,← integral_table,← integral_sub f (clipped_int _)]
  change 0 ≤ (∫ r, error m r a b c ∂radial) ∧ _
  refine ⟨integral_nonneg_of_ae (radial_ae.mono fun r hr => (conditional hr hm div a b c).1),?_⟩
  have t := (integral_mono_ae (e.const_mul (2*(m:ℝ))) (tent_int m (-(a+b+c)))
    (radial_ae.mono fun _ hr => (conditional hr hm div a b c).2)).trans (averaged v _)
  rw [integral_const_mul] at t
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*m)
  refine t.trans (le_of_eq ?_)
  rw [← div_div]
  ring

end FlagResolution.Phase
