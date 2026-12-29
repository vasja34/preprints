module

public import CommonBounds.Reverse

/-! # An angular law through the logarithmic transition -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def comparisonScale (p n t : ℝ) :=
  if p = n then -Real.log t*t^n else t^n/(p-n)
def highRay (p x y : ℝ) := y^p-(y-x)*p*y^(p-1)/2

variable {q : ℝ → ℝ} {a b A p x y R t n c : ℝ}

theorem gauge_pos (l : n ≤ p) (i : 0 < t) (j : t < 1) : 0 < comparisonScale p n t := by
  unfold comparisonScale
  split
  · exact mul_pos (neg_pos.mpr (Real.log_neg i j)) (Real.rpow_pos_of_pos i _)
  rename_i g
  exact div_pos (Real.rpow_pos_of_pos i _) (sub_pos.mpr (l.lt_of_ne (Ne.symm g)))

theorem gauge_limits (l : n ≤ p) (j : 0 < y) (A b : ℝ) :
    Tendsto (fun t : ℝ => powerCombination p n A b (t*y)/comparisonScale p n t) (𝓝[>] 0) (𝓝 (b*y^n)) ∧
    Tendsto (fun t : ℝ => (t*y)^n/comparisonScale p n t) (𝓝[>] 0) (𝓝 ((p-n)*y^n)) := by
  rcases l.eq_or_lt with e|e
  · subst n
    have h : Tendsto (fun t : ℝ => (Real.log t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
    have w := (h.mul_const ((b*Real.log y-A)*y^p)).const_add (b*y^p)
    have k := h.mul_const (-(y^p))
    rw [zero_mul,add_zero] at w
    rw [zero_mul] at k
    rw [sub_self,zero_mul]
    constructor
    · apply w.congr'
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t i
      have z := (Real.log_neg i.1 i.2).ne
      have a := Real.rpow_pos_of_pos i.1 p
      rw [powerCombination,gap_same (mul_pos i.1 j),comparisonScale,ite_eq_left rfl,Real.mul_rpow i.1.le j.le,
        Real.log_mul i.1.ne' j.ne']
      field_simp
      ring
    apply k.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t i
    have z := (Real.log_neg i.1 i.2).ne
    have a := Real.rpow_pos_of_pos i.1 p
    rw [comparisonScale,ite_eq_left rfl,Real.mul_rpow i.1.le j.le]
    field_simp
  have w := ((rpow_zero_limit (sub_pos.mpr e)).mul_const
    ((A*(p-n)-b)*y^p)).const_add (b*y^n)
  rw [zero_mul,add_zero] at w
  constructor
  · apply w.congr'
    filter_upwards [self_mem_nhdsWithin] with t j0
    have i : 0 < t := j0
    have a := Real.rpow_pos_of_pos i n
    have d := sub_pos.mpr e
    have z := (sub_neg.mpr e).ne
    rw [powerCombination,powerGap,ite_eq_right e.ne',comparisonScale,ite_eq_right e.ne',Real.rpow_sub i,
      Real.mul_rpow i.le j.le,Real.mul_rpow i.le j.le]
    field_simp
    ring
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t j0
  have i : 0 < t := j0
  have a := Real.rpow_pos_of_pos i n
  have d := sub_pos.mpr e
  rw [comparisonScale,ite_eq_right e.ne',Real.mul_rpow i.le j.le]
  field_simp

theorem high_value_limit (l : n ≤ criticalExponent a) (j : 0 < y) (A b x : ℝ) :
    Tendsto (fun t : ℝ => (highValue a n A b (t*x) (t*y) -
      gammaSlope a*(t*x+t*y))/comparisonScale (criticalExponent a) n t) (𝓝[>] 0) (𝓝 (b*highRay n x y)) := by
  obtain ⟨u,v⟩ := gauge_limits l j A b
  have w := u.sub (((u.const_mul (criticalExponent a)).sub (v.const_mul b)).const_mul ((y-x)/(2*y)))
  rw [show b*y^n-(y-x)/(2*y)*(criticalExponent a*(b*y^n)-b*((criticalExponent a-n)*y^n)) =
      b*highRay n x y by rw [highRay,Real.rpow_sub_one j.ne'];field_simp;ring] at w
  apply w.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t i
  have g := gauge_pos l i.1 i.2
  have h := basis_times (mul_pos i.1 j) (criticalExponent a) n A b
  unfold highValue highLevel highSlope
  field_simp
  rw [mul_comm n b] at h
  linear_combination (y-x)*h

theorem inside_ray (f : PowerData q a n c) (j : 0 < y) (z : a*y < x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, inputDiagonal q (t*y) ≤ t*x := by
  have e : Tendsto (fun t => inputDiagonal q t/t) (𝓝[>] 0) (𝓝 a) := f.initial
  filter_upwards [self_mem_nhdsWithin, ((e.comp (zoom j)).mul_const y).eventually_le_const z]
    with t g d
  have v : 0 < t := g
  simp only [Function.comp_apply] at d
  field_simp at d
  linarith only [d]

theorem high_law (f : PowerData q a n c) (a0 : 0 < a) (n2 : 2 ≤ n)
    (l : n ≤ criticalExponent a) (j : 0 < y) (e : x ≤ y) (z : a*y < x) :
    Tendsto (fun t : ℝ => rayExcess q a x y t/comparisonScale (criticalExponent a) n t)
      (𝓝[>] 0) (𝓝 (criticalMultiplier a c*highRay n x y)) := by
  have i := (mul_pos a0 j).trans z
  apply between_coefficients f.target_pos
  · intro b b0 b1
    obtain ⟨A,R,r0,u⟩ := high_lower f b0 b1
    refine ⟨_,high_value_limit l j A b x,?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,(zoom j).eventually (Ioc_mem_nhdsGT r0),
      inside_ray f j z] with t v m w
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (u (mul_pos v.1 i).le (mul_le_mul_of_nonneg_left e v.1.le) m.1 m.2 w) _)
      (gauge_pos l v.1 v.2).le
  intro b b1
  obtain ⟨A,R,r0,u⟩ := high_upper f a0 n2 b1
  refine ⟨_,high_value_limit l j A b x,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,(zoom j).eventually (Ioc_mem_nhdsGT r0)]
    with t v m
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (u (mul_pos v.1 i).le (mul_le_mul_of_nonneg_left e v.1.le) m.2) _)
    (gauge_pos l v.1 v.2).le

end CommonBounds
