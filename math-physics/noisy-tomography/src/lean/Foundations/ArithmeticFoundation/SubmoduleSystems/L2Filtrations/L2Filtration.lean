-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

@[ext] structure L2Filtration (L : Type*) [CompleteRankLattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrableOn_Ioi_mul_val : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrableOn_Iio_mul_sub_val : IntegrableOn (fun a => a * (totalRank L - val (step a))) (Set.Iio 0)

structure IsL2Filtration {L : Type*} [CompleteRankLattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrableOn_Ioi_mul_val : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrableOn_Iio_mul_sub_val : IntegrableOn (fun a => a * (totalRank L - val (step a))) (Set.Iio 0)

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
@[reducible] def ofIsL2Filtration (s : ℝ → L) (h : IsL2Filtration s) : L2Filtration L := ⟨s, h.anti, h.left, h.top, h.bot, h.integrableOn_Ioi_mul_val, h.integrableOn_Iio_mul_sub_val⟩
theorem step_in_proof_l2_filtration (x : L2Filtration L) : IsL2Filtration x.step := ⟨x.anti, x.left, x.top, x.bot, x.integrableOn_Ioi_mul_val, x.integrableOn_Iio_mul_sub_val⟩
def integratedRelativeRank (x y : L2Filtration L) (r : ℝ) : ℝ := ∫ a, RealValuedLattice.rel (x.step a) (y.step (a - r))
def l2Dist (x y : L2Filtration L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (integratedRelativeRank x y r + integratedRelativeRank y x r))
end L2Filtration

end ArithmeticProofFramework
