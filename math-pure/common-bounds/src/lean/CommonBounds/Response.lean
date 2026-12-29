module

public import CommonBounds.PivotBound

/-! # Finite bounds and the response to a vanishing deficit cap -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

variable {q f : ℝ → ℝ} {s h t L : ℝ}

theorem InteriorRoot.coefficient_bound (g : InteriorRoot s) (v : Slope q (s^2))
    (e : CoefficientCurve q (s^2) f) (i : h ∈ Ioc (0:ℝ) 1)
    (l : Tendsto (normalRatio q (s^2)) (𝓝[>] 0) (𝓝 L)) :
    f h ≤ L+allowance (s^2) h*(amplitude s/h^(criticalExponent (s^2)-1)) := by
  apply le_of_tendsto_of_tendsto (e i) (l.add_const _)
  filter_upwards [Ioc_mem_nhdsGT (mul_pos g.apex i.1),Ioc_mem_nhdsGT zero_lt_one] with t j k
  have u : UnitPt t := ⟨k.1.le,k.2⟩
  have z := g.under_joined v i.1 u u
  have a := mul_le_of_le_one_left u.1 g.lt.le
  rw [joinedCap,ite_eq_left (And.intro a a),clipMargins] at z
  have b := z.trans (min_le_right _ _)
  rw [perturbation,small_diagonal i.1 u.1 j.2] at b
  simp only [normalRatio,diagonalExcess]
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (Real.rpow_pos_of_pos k.1 _)]
  linarith only [b]

theorem InteriorRoot.response_bounds (g : InteriorRoot s) (v : Slope q (s^2))
    (e : CoefficientCurve q (s^2) f) (i : h ∈ Ioc (0:ℝ) 1)
    (l : Tendsto (normalRatio q (s^2)) (𝓝[>] 0) (𝓝 L)) :
    amplitude s ≤ h^(criticalExponent (s^2)-1)*f h ∧
    h^(criticalExponent (s^2)-1)*f h ≤ h^(criticalExponent (s^2)-1)*L+allowance (s^2) h*amplitude s := by
  have j := Real.rpow_pos_of_pos i.1 (criticalExponent (s^2)-1)
  refine ⟨g.global_floor v e i,?_⟩
  have t := mul_le_mul_of_nonneg_left (g.coefficient_bound v e i l) j.le
  rw [mul_add,mul_left_comm _ (allowance _ _),mul_div_cancel₀ _ j.ne'] at t
  exact t

theorem InteriorRoot.universal_response (g : InteriorRoot s) (v : Slope q (s^2))
    (e : CoefficientCurve q (s^2) f)
    (l : Tendsto (normalRatio q (s^2)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun h : ℝ => h^(criticalExponent (s^2)-1)*f h) (𝓝[>] 0) (𝓝 (amplitude s)) := by
  have a := ((rpow_zero_limit (show 0 < criticalExponent (s^2)-1 by linarith [g.exp])).mul_const L).add_const
    (amplitude s)
  rw [zero_mul,zero_add] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h i
    exact g.global_floor v e i
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h i
  exact (g.response_bounds v e i l).2.trans
    (add_le_add le_rfl (mul_le_of_le_one_left g.amp.le (v.allowance_unit i.1).2))

theorem InteriorRoot.exact_response {ρ τ : ℝ} (g : InteriorRoot s) (v : Slope q (s^2))
    (e : CoefficientCurve q (s^2) f) (i : h ∈ Ioc (0:ℝ) 1)
    (m : 1 ≤ τ) (z : joinSlope s ≤ joinRate s*τ*(τ-1))
    (r : (pivot s+τ)*h ≤ ρ) (d : ∀ ⦃t⦄, UnitPt t → t ≤ ρ → inputDiagonal q t = s^2*t) :
    h^(criticalExponent (s^2)-1)*f h = amplitude s := by
  refine le_antisymm ?_ (g.global_floor v e i)
  apply (le_div_iff₀' (Real.rpow_pos_of_pos i.1 _)).mp
  apply le_of_tendsto (e i)
  filter_upwards [Ioc_mem_nhdsGT (mul_pos g.apex i.1),Ioc_mem_nhdsGT zero_lt_one] with t j k
  have u : UnitPt t := ⟨k.1.le,k.2⟩
  have o := g.linear_under v i.1 m z r d u u
  rw [small_diagonal i.1 u.1 j.2] at o
  rw [normalRatio,diagonalExcess,div_le_iff₀ (Real.rpow_pos_of_pos k.1 _)]
  linarith only [o]

end CommonBounds
