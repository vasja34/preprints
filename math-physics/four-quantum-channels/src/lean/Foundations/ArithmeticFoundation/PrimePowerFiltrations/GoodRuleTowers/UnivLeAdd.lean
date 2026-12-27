-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule
import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.FEqSubMembership
import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.CellIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
open RadialMetricAction
theorem TopComapBoundConstData.cell_iff {J : Type} [Countable J] {x x' : J → L2Filtration L} (h : TopComapBoundConstData x x') :
    ∃ C : MeasurableSpaceMeasureFinCellData (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, PairingsCancelAt (x j) (x' j) S) → C.MeasurableSetCellCondition S := ValBotCellTheory.cell_iff h
theorem TopComapBoundConstData.strict_mono_eq_univ {J : Type} [Fintype J] {x x' : J → L2Filtration L} (h : TopComapBoundConstData x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (subMembership : Lp ℝ 2 ν → L2Filtration L), Isometry subMembership ∧
      (∀ f g, subMembership (f + g) = subMembership f ⊞₂ subMembership g) ∧ (∀ (c : ℝ≥0) f, subMembership ((c : ℝ) • f) = c • subMembership f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ subMembership f = x j ∧ subMembership (-f) = x' j) ∧
      (∀ f, (subMembership f).rankMeasure = ν.map f) ∧
      ∀ S, (∀ j, PairingsCancelAt (x j) (x' j) S) → ∀ f, PairingsCancelAt (subMembership f) (subMembership (-f)) S := by
  obtain ⟨C, coord, comapBound⟩ := h.cell_iff
  exact ⟨C.ν, C.fin, C.subMembership, C.isometry_sub_membership, C.sub_membership_identity, C.sub_membership_identity_good_rule_towers,
    fun j => MeasurableSetIciMeasureRealComplTheory.f_eq_sub_membership C (measurable_pi_apply j) (coord j), C.sub_membership_identity_sub_membership,
    fun S hS => (C.s_eq_step_shift_is_compl S).1 (comapBound S hS)⟩
theorem univ_le_add {J : Type} {x x' : J → L2Filtration L} (C : MeasurableSpaceMeasureFinCellData (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.subMembership f = x j ∧ C.subMembership (-f) = x' j :=
  MeasurableSetIciMeasureRealComplTheory.f_eq_sub_membership C (measurable_pi_apply j) (h j)
end L2Filtration

end ArithmeticProofFramework
