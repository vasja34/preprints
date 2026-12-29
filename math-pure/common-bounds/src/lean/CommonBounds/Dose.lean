module

public import CommonBounds.Sharp
public import CommonBounds.Compare
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.DSlope

/-! # Integrating a forced contact curve
The cutoff keeps all auxiliary functions finite on the real line. Only the
part with t^a below 1/2 is used. -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology intervalIntegral

def remainingWeight (a t : ℝ) : ℝ := 1 - min (t^a) (1/2)
def integralWeight (a t : ℝ) := (remainingWeight a t)^(-(2/a))
def integratedWeight (a t : ℝ) := ∫ x in (0:ℝ)..t, integralWeight a x
def coreLevel (a t : ℝ) := t - (remainingWeight a t)^(2/a) * integratedWeight a t
def slopeRatio (a t : ℝ) := (remainingWeight a t)^(2/a-1) * dslope (integratedWeight a) 0 t
def coreSlope (a t : ℝ) := t^a * slopeRatio a t
def changePower (a t : ℝ) := t^(1-a)
def Inner (a t : ℝ) := 0 < t ∧ t^a < 1/2

variable {a t : ℝ}

theorem spare_pos (a t : ℝ) : 0 < remainingWeight a t := by
  unfold remainingWeight
  linarith [min_le_right (t^a) (1/2)]

theorem Inner.spare (i : Inner a t) : remainingWeight a t = 1-t^a := by
  rw [remainingWeight,min_eq_left i.2.le]

theorem spare_cont (h : 0 < a) : Continuous (remainingWeight a) :=
  continuous_const.sub ((continuous_id'.rpow_const (fun _ => Or.inr h.le)).min continuous_const)

theorem weight_cont (h : 0 < a) : Continuous (integralWeight a) :=
  (spare_cont h).rpow_const (fun s => Or.inl (spare_pos a s).ne')

theorem primitive_diff (h : 0 < a) (t : ℝ) :
    HasDerivAt (integratedWeight a) (integralWeight a t) t :=
  integral_hasDerivAt_right ((weight_cont h).intervalIntegrable 0 t)
    ((weight_cont h).stronglyMeasurableAtFilter _ _) (weight_cont h).continuousAt

theorem primitive_zero (a : ℝ) : integratedWeight a 0 = 0 := by simp [integratedWeight]

theorem primitive_avg (a t : ℝ) : t * dslope (integratedWeight a) 0 t = integratedWeight a t := by
  simpa only [sub_zero, primitive_zero,smul_eq_mul] using sub_smul_dslope (integratedWeight a) 0 t

theorem ratio_k_zero (h : 0 < a) : slopeRatio a 0 = 1 := by
  rw [slopeRatio,dslope_same,(primitive_diff h 0).deriv,integralWeight,remainingWeight,Real.zero_rpow h.ne',
    min_eq_left (by norm_num : (0:ℝ) ≤ 1/2),sub_zero,Real.one_rpow,Real.one_rpow,one_mul]

theorem ratio_k_cont (h : 0 < a) : Continuous (slopeRatio a) := by
  apply ((spare_cont h).rpow_const (p := 2/a-1)
    (fun s => Or.inl (spare_pos a s).ne')).mul
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with i|i
  · subst t
    exact continuousAt_dslope_same.mpr (primitive_diff h 0).differentiableAt
  exact (continuousAt_dslope_of_ne i).mpr (primitive_diff h t).continuousAt

theorem core_k_cont (h : 0 < a) : Continuous (coreSlope a) :=
  (continuous_id'.rpow_const (fun _ => Or.inr h.le)).mul (ratio_k_cont h)

theorem core_d_cont (h : 0 < a) : Continuous (coreLevel a) :=
  continuous_id'.sub (((spare_cont h).rpow_const (fun s => Or.inl (spare_pos a s).ne')).mul
    (show Continuous (integratedWeight a) from continuous_iff_continuousAt.mpr fun t => (primitive_diff h t).continuousAt))

theorem core_k_zero (h : 0 < a) : coreSlope a 0 = 0 := by rw [coreSlope,Real.zero_rpow h.ne',zero_mul]

theorem core_d_zero (a : ℝ) : coreLevel a 0 = 0 := by rw [coreLevel,primitive_zero,mul_zero,sub_zero]

theorem Inner.product (i : Inner a t) : changePower a t * t^a = t := by
  rw [changePower,← Real.rpow_add i.1,sub_add_cancel,Real.rpow_one]

theorem Inner.wide (i : Inner a t) : t < changePower a t := by
  have j : 0 < changePower a t := Real.rpow_pos_of_pos i.1 _
  nlinarith [i.product,i.2]

theorem Inner.level (i : Inner a t) : coreLevel a t + (changePower a t-t)*coreSlope a t = t := by
  unfold coreLevel coreSlope slopeRatio
  rw [show (changePower a t - t) * (t^a * ((remainingWeight a t)^(2/a-1) * dslope (integratedWeight a) 0 t)) =
      (changePower a t * t^a - t * t^a) * ((remainingWeight a t)^(2/a-1) * dslope (integratedWeight a) 0 t) by ring,
      i.product, show t - t*t^a = t*remainingWeight a t by rw [i.spare]; ring,
      Real.rpow_sub_one (spare_pos a t).ne',← primitive_avg a t]
  have j := spare_pos a t
  field_simp
  ring

theorem Inner.nb (h : 0 < a) (i : Inner a t) : ∀ᶠ s in 𝓝 t, Inner a s :=
  (lt_mem_nhds i.1).and (((continuous_id'.rpow_const (p:=a)
    (fun _ => Or.inr h.le)).continuousAt).eventually (gt_mem_nhds i.2))

theorem Inner.diff (h : 0 < a) (i : Inner a t) :
    HasDerivAt (coreLevel a) (2*coreSlope a t) t := by
  have sp : HasDerivAt (remainingWeight a) (-(1*a*t^(a-1))) t := by
    apply HasDerivAt.congr_of_eventuallyEq
      (((hasDerivAt_id' t).rpow_const (p:=a) (Or.inl i.1.ne')).const_sub 1)
    exact (i.nb h).mono fun s j => j.spare
  have out := (hasDerivAt_id' t).sub
    ((sp.rpow_const (p:=2/a) (Or.inl (spare_pos a t).ne')).mul (primitive_diff h t))
  convert out using 1
  · rfl
  change 2*coreSlope a t = 1-(_ + (remainingWeight a t)^(2/a)*integralWeight a t)
  rw [integralWeight,← Real.rpow_add (spare_pos a t),add_neg_cancel,Real.rpow_zero,
      Real.rpow_sub_one i.1.ne',← primitive_avg a t, coreSlope,slopeRatio]
  have t0 := i.1
  field_simp
  ring

end CommonBounds
