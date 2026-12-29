module

public import FlagResolution.Intruder

/-! # Convergence in total variation can hide divergent normalized cost -/

@[expose] public section
noncomputable section
namespace FlagResolution.Design
open Filter Topology Real Set

def bias (n : ℕ) := √(1/√((n:ℝ)+2))

theorem bias_ok (n : ℕ) : bias n ∈ Ioo (0:ℝ) 1 := by
  have h := Real.sq_sqrt (show 0 ≤ (n:ℝ)+2 by positivity)
  have e : 1 < √((n:ℝ)+2) := by
    nlinarith [Real.sqrt_nonneg ((n:ℝ)+2),Nat.cast_nonneg (α := ℝ) n]
  unfold bias
  refine ⟨by positivity,?_⟩
  have u := Real.sq_sqrt (show 0 ≤ 1/√((n:ℝ)+2) by positivity)
  nlinarith [(div_lt_one (by positivity : 0 < √((n:ℝ)+2))).mpr e]

def failed (n : ℕ) := skew n (bias n)

theorem failed_mesh (n : ℕ) : Mesh (failed n) n := skew_mesh (bias_ok n) _

theorem root_grows : Tendsto (fun n : ℕ => √((n:ℝ)+2)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

theorem invisible : Tendsto (fun n => deviation (failed n) n) atTop (𝓝 0) := by
  have x := (root_grows.const_div_atTop 1).sqrt.const_mul (2*I)
  rw [Real.sqrt_zero,mul_zero] at x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds x
    (fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun n => skew_l1 (bias_ok n) n)

theorem spreads : Tendsto (fun n => dispersion (failed n) n) atTop atTop := by
  simp_rw [failed,fun n => skew_l2 (bias_ok n) n]
  apply Tendsto.const_mul_atTop (sq_pos_of_pos calibration_pos)
  apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-2) root_grows)
  intro n
  have h : 0 < (n:ℝ)+2 := by positivity
  have l := Real.sq_sqrt h.le
  have u : 1 ≤ √((n:ℝ)+2) := by nlinarith [Real.sqrt_nonneg ((n:ℝ)+2),Nat.cast_nonneg (α := ℝ) n]
  rw [bias,Real.sq_sqrt (by positivity),← mul_div_assoc,
    le_div_iff₀ (Real.sqrt_pos.mpr h)]
  nlinarith

theorem costly : Tendsto (fun n => size n * bill Q (failed n) n) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (spreads.const_mul_atTop (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [res_limit.eventually (gt_mem_nhds (sq_pos_of_pos calibration_pos))] with n hn
  have e : residue n < I^2 := hn
  linarith [(stability (failed_mesh n)).1]

end FlagResolution.Design
