-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem rangeStepStepConst.matrix_bound_bot_val_bot_gt {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (p p' y y' : X) :
    conePairing y y' - √(dist p p' ^ 2 + radius y ^ 2 - 2 * (conePairing p' y - conePairing p y)) * radius y' ≤ conePairing p' y' - conePairing p y' := by
  have is_open_mem_target : dist (p ⊞₂ y) p' ≤ √(dist p p' ^ 2 + radius y ^ 2 - 2 * (conePairing p' y - conePairing p y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := matrix_bound p' p y
    rw [integrable_on_eq_ioi, integrable_on_eq_ioi, pow_eq_matrix, matrix_identity _ p', matrix_identity p p']
    linarith
  have h₁ := (matrix_le_dist y' _ _).trans (mul_le_mul_of_nonneg_left is_open_mem_target (value_nonneg y'))
  have h₂ := matrix_bound y' p y
  rw [matrix_identity y y', matrix_identity p' y', matrix_identity p y']
  linarith

namespace SaturatedFiltration
variable (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def botValBotGt (z z' : M.F) (q : ℕ) : ℝ := conePairing (subSaturatedFamilies z' q) (c.supportMemIdeal g hg q) - conePairing (subSaturatedFamilies z q) (c.supportMemIdeal g hg q)

theorem tendsto_gt_at_top_bot_val_bot_gt (z z' : M.F) :
    Tendsto (fun q : ℕ => c.botValBotGt hg z z' q / q) atTop (𝓝 (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) := by
  simpa only [botValBotGt, ← sub_div, sub_sub_sub_cancel_right] using (c.tendsto_gt_matrix_pull_eq_mul hg z').sub (c.tendsto_gt_matrix_pull_eq_mul hg z)
end SaturatedFiltration

theorem rangeStepStepConst.a_le_b_bot_val_bot_gt {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (hvImpl : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu hvImpl fun q => div_le_div_of_nonneg_right (h q) q.cast_nonneg

theorem rangeStepStepConst.tendsto_gt_at_top_integral_le_real (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem rangeStepStepConst.mul_identity_bot_val_bot_gt (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt q.cast_nonneg]

end BinaryForms
end ArithmeticProofFramework
