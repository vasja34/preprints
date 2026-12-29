module

public import CommonBounds.Strip
public import Mathlib.Analysis.Calculus.LHopital

/-! # Off-diagonal asymptotics for every positive direction -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def rayCost (p x y : ℝ) :=
  x*y^(powerIndex p) + (1-powerIndex p)/(1+powerIndex p)*y^(1+powerIndex p)

variable {a p R s x y : ℝ} {B : Sheet}

theorem ratio_k_limit (h : 0 < a) :
    Tendsto (slopeRatio a) (𝓝[>] 0) (𝓝 1) := by
  have m : Tendsto (slopeRatio a) (𝓝[>] 0) (𝓝 (slopeRatio a 0)) :=
    (ratio_k_cont h).continuousAt.continuousWithinAt
  rwa [ratio_k_zero h] at m

theorem core_d_limit (h : 0 < a) :
    Tendsto (fun t : ℝ => coreLevel a t / t^(1+a)) (𝓝[>] 0) (𝓝 (2/(1+a))) := by
  obtain ⟨r,r0,w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((rpow_zero_limit h).eventually_lt_const (by norm_num : (0:ℝ) < 1/2))
  apply HasDerivAt.lhopital_zero_right_on_Ioo (f':=fun x => 2*coreSlope a x)
    (g':=fun x => (1+a)*x^a) r0
  · intro z v
    exact Inner.diff h ⟨v.1,w (Ioo_subset_Ioc_self v)⟩
  · intro z v
    have k := Real.hasDerivAt_rpow_const (p:=1+a) (Or.inl v.1.ne')
    rwa [add_sub_cancel_left] at k
  · intro z v
    exact (mul_pos (by linarith) (Real.rpow_pos_of_pos v.1 a)).ne'
  · have m : Tendsto (coreLevel a) (𝓝[>] 0) (𝓝 (coreLevel a 0)) :=
      (core_d_cont h).continuousAt.continuousWithinAt
    rwa [core_d_zero] at m
  · exact rpow_zero_limit (by positivity)
  have q := ((ratio_k_limit h).const_mul 2).div_const (1+a)
  rw [mul_one] at q
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin] with t e
  have j := Real.rpow_pos_of_pos (show 0 < t from e) a
  rw [coreSlope]
  field_simp

theorem zoom (j : 0 < y) :
    Tendsto (fun t : ℝ => t*y) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have g : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using g.mul_const y
  filter_upwards [self_mem_nhdsWithin] with t e
  exact mul_pos (show 0 < t from e) j

theorem fan_cost (i : 1 < p) (j : 0 < y) (e : y ≤ x) :
    Tendsto (fun t : ℝ => affineSheet (coreLevel (powerIndex p)) (coreSlope (powerIndex p)) (t*y) (t*x)/t^(1+powerIndex p))
      (𝓝[>] 0) (𝓝 (rayCost p x y)) := by
  let a := powerIndex p
  have h : 0 < a := (alpha_range i).1
  have m := (((core_d_limit h).comp (zoom j)).mul_const (y^(1+a))).add
    (((ratio_k_limit h).comp (zoom j)).mul_const ((x-y)*y^a))
  have k : 2/(1+a)*y^(1+a) + 1*((x-y)*y^a) = rayCost p x y := by
    change _ = x*y^a + (1-a)/(1+a)*y^(1+a)
    rw [Real.rpow_add j,Real.rpow_one]
    field_simp
    ring
  rw [k] at m
  apply m.congr'
  filter_upwards [self_mem_nhdsWithin] with t v
  have t0 : 0 < t := v
  simp only [Function.comp_apply,fan_order (mul_le_mul_of_nonneg_left e t0.le),coreSlope,← show a = powerIndex p from rfl,
    Real.mul_rpow t0.le j.le, Real.rpow_add t0,Real.rpow_one]
  have w := Real.rpow_pos_of_pos j (1+a)
  have z := Real.rpow_pos_of_pos t0 a
  field_simp

theorem strip_cost (i : 1 < p) (j : 0 < y) (e : y ≤ x) :
    Tendsto (fun t : ℝ => stripValue p (t*y) (t*x)/t^(1+powerIndex p))
      (𝓝[>] 0) (𝓝 (rayCost p x y)) := by
  have v := fan_cost i j e
  have h := v.mul (rpow_zero_limit (alpha_range i).1)
  rw [mul_zero] at h
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin,h.eventually_le_const j] with t w b
  have t0 : 0 < t := w
  rw [stripValue,clipMargins,min_eq_left (mul_le_mul_of_nonneg_left e t0.le)]
  have z : 0 < t^powerIndex p := Real.rpow_pos_of_pos t0 _
  rw [Real.rpow_add t0,Real.rpow_one] at b
  field_simp at b
  rw [min_eq_right (by linarith only [b])]

theorem OptimumStrip.limit (f : OptimumStrip p R s B) (i : 1 < p) (u : 0 < s)
    (j : 0 < y) (e : y ≤ x) :
    Tendsto (fun t : ℝ => B (t*y) (t*x)/t^(1+powerIndex p)) (𝓝[>] 0) (𝓝 (rayCost p x y)) ∧
    Tendsto (fun t : ℝ => B (t*x) (t*y)/t^(1+powerIndex p)) (𝓝[>] 0) (𝓝 (rayCost p x y)) := by
  have g := tendsto_nhdsWithin_iff.mp (zoom j)
  have h := tendsto_nhdsWithin_iff.mp (zoom (j.trans_le e))
  have b : ∀ᶠ t : ℝ in 𝓝[>] 0, UnitPt (t*x) ∧ UnitPt (t*y) ∧ t*y ≤ s :=
    (h.2.and (h.1.eventually_le_const zero_lt_one)).and
      ((g.2.and (g.1.eventually_le_const zero_lt_one)).and (g.1.eventually_le_const u))
      |>.mono fun _ k => ⟨⟨le_of_lt k.1.1,k.1.2⟩,⟨le_of_lt k.2.1.1,k.2.1.2⟩,k.2.2⟩
  constructor <;> apply (strip_cost i j e).congr' <;> filter_upwards [b] with t v
  · rw [f.2.2.1 v.2.1 v.1 (min_le_of_left_le v.2.2)]
  rw [f.2.2.1 v.1 v.2.1 (min_le_of_right_le v.2.2),stripValue,clip_fan_sym]

end CommonBounds
