-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.MixedMoment
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.NormLePow
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.TendstoGtAtTop

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
theorem value_eq_zero_strict_mono_gt_step (x : L2Filtration L) : l2Dist x x = 0 := IntegrableSqMeasureTheory.value_eq_zero_strict_mono_gt_step x
theorem add_comm_metric_space_eq (x y : L2Filtration L) : l2Dist x y = l2Dist y x := by simp only [l2Dist, add_comm]
theorem add_bound_strict_mono_gt_step (x y z : L2Filtration L) : l2Dist x z ≤ l2Dist x y + l2Dist y z := IntegrableSqMeasureTheory.add_bound_strict_mono_gt_step x y z
theorem x_eq_y_strict_mono_gt_step {x y : L2Filtration L} (h : l2Dist x y = 0) : x = y := IntegrableSqMeasureTheory.x_eq_y_strict_mono_gt_step h
instance : MetricSpace (L2Filtration L) where
  dist := l2Dist
  dist_self := value_eq_zero_strict_mono_gt_step
  dist_comm := add_comm_metric_space_eq
  dist_triangle := add_bound_strict_mono_gt_step
  eq_of_dist_eq_zero := x_eq_y_strict_mono_gt_step
theorem dist_eq_ioi (x y : L2Filtration L) : dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (integratedRelativeRank x y r + integratedRelativeRank y x r)) := rfl
theorem dist_sq_eq_integral_sq_sub (x y : L2Filtration L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointRankMeasure x y := pow_eq_measure x y
theorem integrable_le_dist (x y : L2Filtration L) : Integrable (fun a => RealValuedLattice.rankDistance (x.step a) (y.step a)) ∧
    ∫ a, RealValuedLattice.rankDistance (x.step a) (y.step a) ≤ √(totalRank L) * dist x y :=
  ⟨IntegrableSqMeasureTheory.integrable_gt_step_int_of_real_of_nonpos x y, IntegrableSqMeasureTheory.integrable_le_dist x y⟩
theorem range_strict_bound_norm_le_pow (x : L2Filtration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : L2Filtration L, (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε := IntegrableSqMeasureTheory.range_strict_bound_norm_le_pow x hε
theorem dense_finite_range : Dense {x : L2Filtration L | (Set.range x.step).Finite} := fun x =>
  Metric.mem_closure_iff.2 fun _ hε => (range_strict_bound_norm_le_pow x hε).imp fun _ h => ⟨h.1, h.2.2⟩
theorem complete_space : CompleteSpace (L2Filtration L) :=
  Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (fun _ => by positivity) fun u hu =>
    (IntegrableSqMeasureTheory.tendsto_gt_at_top_l2_filtrations u hu).imp fun _ => tendsto_iff_dist_tendsto_zero.2
theorem strict_mono_gt_step {x : ℕ → L2Filtration L} {y : L2Filtration L} (h : Tendsto x atTop (𝓝 y)) : ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => RealValuedLattice.rankDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  IntegrableSqMeasureTheory.strict_mono_gt_step (tendsto_iff_dist_tendsto_zero.1 h)
end L2Filtration

end ArithmeticProofFramework
