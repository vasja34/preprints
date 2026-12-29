module

public import FlagResolution.Radial

/-! # Integrating conditional ranks, including all three-label observations -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real MeasureTheory

theorem ramp_pair_mean (a b : ℝ) :
    (∫ r, pair (ramp r) a b ∂radial) = pair Q a b := by
  by_cases h : a+b < 0
  · have u : Integrable (fun r => ramp r a + ramp r b) radial :=
      (ramp_int a).add (ramp_int b)
    simp only [pair,h,ite_true]
    rw [integral_sub u (integrable_const _),integral_add (ramp_int a) (ramp_int b),
      ramp_mean,ramp_mean,integral_const,probReal_univ,one_smul]
  · simp [pair,h]

theorem ramp_triple_mean (c a b : ℝ) :
    (∫ r, flat (ramp r) (.T c a b) ∂radial) = flat Q (.T c a b) := by
  by_cases h : inside c a b
  · have u : Integrable (fun r => ramp r c + ramp r a) radial :=
      (ramp_int c).add (ramp_int a)
    have v : Integrable (fun r => ramp r c + ramp r a + ramp r b) radial := u.add (ramp_int b)
    have w : Integrable (fun r => ramp r c + ramp r a + ramp r b - 2) radial :=
      v.sub (integrable_const _)
    simp only [flat,h,ite_true]
    rw [integral_add w (ramp_int _),integral_sub v (integrable_const _),integral_add u
      (ramp_int _),integral_add (ramp_int _) (ramp_int _),ramp_mean,ramp_mean,ramp_mean,ramp_mean,
      integral_const,probReal_univ,one_smul]
  · simp [flat,h]

theorem radial_mean (i : Query) : (∫ r, flat (ramp r) i ∂radial) = flat Q i := by
  cases i with
  | A a | B a | C a => exact ramp_mean _
  | AB a b | CA a b | CB a b => exact ramp_pair_mean _ _
  | T c a b => exact ramp_triple_mean _ _ _

theorem integral_table (i : Query) :
    (∫ r, clipped (ramp r) i ∂radial) = flat Q i :=
  (integral_congr_ae (radial_ae.mono (fun _ hr => ramp_table hr i))).trans (radial_mean i)

theorem clipped_int (i : Query) : Integrable (fun r => clipped (ramp r) i) radial := by
  cases i with
  | A | B | C => exact ramp_int _
  | AB a b | CA a b | CB a b =>
    exact (((ramp_int a).add (ramp_int b)).sub (integrable_const _)).sup (integrable_const _)
  | T c a b =>
    exact ((((ramp_int c).add (ramp_int a)).add (ramp_int b)).sub
      (integrable_const _)).sup (integrable_const _)

end FlagResolution
