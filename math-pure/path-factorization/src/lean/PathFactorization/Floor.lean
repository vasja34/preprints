module

public import PathFactorization.Orbit

/-! From the two possible types of invariant chains to separation from the
optimal direction. No optimizer is assumed in the union of marked supports. -/
@[expose] public section
noncomputable section
namespace PathFactorization.Mask
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open scoped NNReal Classical

variable {E : Type*} [MetricSpace E] [RadialMetricAction E] [IsCompleteCAT0 E]
  {k : ℝ} {H : Three E} {z X : E}

/-- The first alternative uses transport against a binary input on chains missing
the full pair. The second retains the three successive scores on a parity chain. -/
def Layers (H : Three E) (k : ℝ) (X z : E) : Prop :=
  3*conePairing H.p z ≤ conePairing X z ∨
    ∃ r a b : ℝ, a ≤ r ∧ b ≤ a ∧ radius z ^ 2 = r^2+a^2+b^2 ∧
      conePairing H.p z = a ∧ conePairing H.d z = k*r+(h-k)*b

omit [IsCompleteCAT0 E] in
theorem layer_floor (hk : 0 ≤ k) (ht : k ≤ 1/2) (hx : radius X^2 = 3)
    (hl : Layers H k X z) (hd : Demand H z) :
    base k ≤ radius z^2 := by
  rcases hl with ho|⟨r,a,b,hr,_,hz,h₁,h₂⟩
  · have hm := ho.trans ((le_abs_self _).trans (matrix_le_mul X z))
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
      (show 3 ≤ radius X * radius z by linarith [hd.1]) 2
    rw [mul_pow,hx] at he
    linarith [base_bound hk ht]
  · rw [hz]
    exact invariant_floor hk ht (hd.1.trans_eq h₁) hr (hd.2.2.trans_eq h₂)

theorem scale_layers (hl : Layers H k X z) (t : ℝ≥0) : Layers H k X (t • z) := by
  rcases hl with ho|⟨r,a,b,hr,hb,hz,h₁,h₂⟩
  · left
    rw [matrix_identity_cat0_geometry,matrix_identity_cat0_geometry,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ho t.coe_nonneg
  right
  refine ⟨t*r,t*a,t*b,mul_le_mul_of_nonneg_left hr t.coe_nonneg,
    mul_le_mul_of_nonneg_left hb t.coe_nonneg,?_,?_,?_⟩
  · rw [valuation_identity_distance_under_scaling,mul_pow,hz]
    ring
  · rw [matrix_identity_cat0_geometry,h₁]
  · rw [matrix_identity_cat0_geometry,h₂]
    ring

theorem layer_ceiling (hk : 0 ≤ k) (ht : k ≤ 1/2) (hx : radius X^2 = 3)
    (hl : Layers H k X z) (hz : radius z = 1)
    {a : ℝ} (ha : clears (list H) z a) : a ≤ 1/√(base k) := by
  by_cases hp : a ≤ 0
  · exact hp.trans (by positivity)
  let t := a.toNNReal⁻¹
  have he : (t:ℝ) = a⁻¹ := by simp [t,Real.coe_toNNReal _ (le_of_not_ge hp)]
  have hm : Demand H (t • z) := by
    apply (demand_iff H _).mpr
    intro i
    rw [matrix_identity_ideal_ind_rename_bind_data,he,le_inv_mul_iff₀ (lt_of_not_ge hp),mul_one]
    exact ha i
  have hs := layer_floor hk ht hx (scale_layers hl t) hm
  rw [valuation_identity_distance_under_scaling,he,hz,mul_one] at hs
  have hb : 0 < base k := by unfold base; positivity
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hb),mul_comm,← le_div_iff₀ (lt_of_not_ge hp),
    one_div,Real.sqrt_le_iff]
  exact ⟨(inv_pos.mpr (lt_of_not_ge hp)).le,hs⟩

theorem reciprocal_gap {d : ℝ} (hd : 0 < d) (hc : cost d < base k - saving)
    (hb : base k ≤ 8/3) :
    saving/12 < d-1/√(base k) := by
  let r := √(cost d)
  let b := √(base k)
  have hp : 0 < cost d := by unfold cost; positivity
  have hp' : 0 < base k := by unfold base; positivity
  have hs : 0 < saving := by unfold saving; norm_num
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hq : 0 < b := Real.sqrt_pos.mpr hp'
  have h₁ : r^2 = cost d := Real.sq_sqrt hp.le
  have h₂ : b^2 = base k := Real.sq_sqrt hp'.le
  have he : d = 1/r := by
    unfold r cost
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hd.le,one_div,one_div,inv_inv]
  have hu : (r*b)*(b+r) ≤ 12 := by
    have ht : r*b ≤ 3 := by nlinarith [sq_nonneg (r-b)]
    have hv : b+r ≤ 4 := by nlinarith [sq_nonneg (r-b)]
    exact (mul_le_mul ht hv (by positivity) (by norm_num)).trans (by norm_num)
  change saving/12 < d-1/b
  rw [he,div_sub_div _ _ hr.ne' hq.ne']
  field_simp
  have hw : saving*(r*b) < 12*(b-r) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ b+r by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hu hs.le]
  linarith

end PathFactorization.Mask
