module

public import FlagResolution.Upper

/-! # Comparison of the lower and upper coefficients of the minimax error -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Filter Topology Design

theorem bin_limit : Tendsto (fun D : ℕ => (bins D:ℝ)/D) atTop (𝓝 (1/2)) := by
  have l := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 3).const_sub (1/2)
  rw [sub_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with D h
    have t : (D:ℝ) < 2*(bins D:ℝ)+6 := by exact_mod_cast (room D).2
    have d : (0:ℝ) < D := by exact_mod_cast h
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with D h
    have d : (0:ℝ) < D := by exact_mod_cast h
    have t : 2*(bins D:ℝ) ≤ D := by exact_mod_cast (room D).1
    field_simp
    linarith

theorem upper_limit : Tendsto (fun D : ℕ => (D:ℝ)^2 * upper D) atTop (𝓝 (4*peak/3)) := by
  have e := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 2
  have k := tendsto_const_nhds (x := peak) |>.div
    (((bin_limit.pow 2).sub (e.pow 2)).const_mul 3) (by norm_num)
  rw [show peak/(3*((1/2:ℝ)^2-0^2)) = 4*peak/3 by ring] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with D h
  have d : (0:ℝ) < D := by exact_mod_cast h
  dsimp [upper]
  rw [div_pow,div_pow,← sub_div,← mul_div_assoc,div_div_eq_mul_div,mul_comm peak,
    mul_div_assoc]
  norm_num

def normalized (z : ℝ) (D : ℕ) := (D:ℝ)^2 * risk D z

theorem rates {z : ℝ} (p : 0 ≤ z) :
    1/(4*(6*z+1)*I^2) ≤ liminf (normalized z) atTop ∧
    liminf (normalized z) atTop ≤ limsup (normalized z) atTop ∧
    limsup (normalized z) atTop ≤ 4*peak/3 := by
  have l : coefficient z ≤ᶠ[atTop] normalized z := by
    filter_upwards [eventually_ge_atTop 6,budget_limit.eventually (eventually_gt_atTop 0)]
      with D hd hb
    exact coefficient_le p (by omega) hb (exists_fit hd p)
  have r : normalized z ≤ᶠ[atTop] fun D : ℕ => (D:ℝ)^2 * upper D := by
    filter_upwards [eventually_ge_atTop 6] with D hd
    exact mul_le_mul_of_nonneg_left (comparison hd p).2 (sq_nonneg _)
  have lo := (coefficient_limit p).isBoundedUnder_ge
  have hi := upper_limit.isBoundedUnder_le
  have b := lo.mono_ge l
  have t := hi.mono_le r
  rw [← (coefficient_limit p).liminf_eq,← upper_limit.limsup_eq]
  exact ⟨liminf_le_liminf l lo t.isCoboundedUnder_ge,liminf_le_limsup t b,
    limsup_le_limsup r b.isCoboundedUnder_le hi⟩

end FlagResolution
