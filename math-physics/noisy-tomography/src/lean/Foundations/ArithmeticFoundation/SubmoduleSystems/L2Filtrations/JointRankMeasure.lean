-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.CompStep
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.Slice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
theorem exists_joint_rank_measure (x y : L2Filtration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) := IntegrableSqMeasureTheory.univ_eq_enn_real x y
def jointRankMeasure (x y : L2Filtration L) : Measure (ℝ × ℝ) := (exists_joint_rank_measure x y).choose
def rankMeasure (x : L2Filtration L) : Measure ℝ := (jointRankMeasure x x).map Prod.fst
def firstMoment (x : L2Filtration L) : ℝ := ∫ a, a ∂x.rankMeasure
def integratedDegree (deg : L → ℝ) (x : L2Filtration L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end L2Filtration
def L2Filtration.shiftByNegFirstMoment {L : Type*} [CompleteRankLattice L] (y : L2Filtration L) : L2Filtration L := y.shift (-y.firstMoment)

end ArithmeticProofFramework
