-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.ProdIdentity
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.PowEqMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
def mixedMoment (x y : L2Filtration L) : ℝ := ∫ p, p.1 * p.2 ∂jointRankMeasure x y
theorem pow_eq_measure (x y : L2Filtration L) : l2Dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointRankMeasure x y := IntegrableSqMeasureTheory.pow_eq_measure x y
theorem integrable_gt_rel (x y : L2Filtration L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => RealValuedLattice.rel (x.step a) (y.step (a - r)) := IntegrableSqMeasureTheory.integrable_gt_rel x y r
theorem max_identity_det_gt_from_blocks (x y : L2Filtration L) (r : ℝ) (hr : 0 ≤ r) : integratedRelativeRank x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointRankMeasure x y :=
  IntegrableSqMeasureTheory.max_identity_det_gt_from_blocks x y r
theorem integrable_on_ioi (x y : L2Filtration L) : IntegrableOn (integratedRelativeRank x y) (Set.Ioi 0) := IntegrableSqMeasureTheory.integrable_on_ioi x y
theorem step_mem_s {S : Sublattice L} {x y : L2Filtration L} (hx : (Set.range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (convolution x y).step c ∈ S := IsUpperSetMeasurableSndTheory.step_mem_s hx hxS hyS c
theorem convolution_comm (x y : L2Filtration L) : convolution x y = convolution y x := IsUpperSetMeasurableSndTheory.convolution_comm x y
theorem deg_bound_in_proof_frame_pre (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : L2Filtration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (convolution x y) :=
  IsUpperSetMeasurableSndTheory.deg_bound_in_proof_frame_pre deg S h0 sup hx hy hxS hyS
theorem measure_identity_step_eq_indicator (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (x y : L2Filtration L) :
    jointRankMeasure (comp φ hφ x) (comp ψ hψ y) = (jointRankMeasure x y).map fun p => (φ p.1, ψ p.2) := IsUpperSetMeasurableSndTheory.measure_identity_step_eq_indicator φ ψ hφ hψ x y
theorem measure_identity_l2_filtrations (x : L2Filtration L) : jointRankMeasure x x = x.rankMeasure.map fun a => (a, a) := IsUpperSetMeasurableSndTheory.measure_identity_l2_filtrations x
theorem measure_identity_l2_filtration (s t : ℝ≥0) (x y : L2Filtration L) :
    jointRankMeasure (dilate s x) (dilate t y) = (jointRankMeasure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  IsUpperSetMeasurableSndTheory.measure_identity_l2_filtration s t x y
theorem eval_iff_eq_measure (x y : L2Filtration L) : jointRankMeasure x (convolution x y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2) := IsUpperSetMeasurableSndTheory.eval_iff_eq_measure x y
theorem add_identity_mul_mem_of_real (x y : L2Filtration L) : (convolution x y).rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := IsUpperSetMeasurableSndTheory.add_identity_mul_mem_of_real x y
theorem measure_integrable_bound (z : L2Filtration L) {x y : L2Filtration L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    mixedMoment z x + mixedMoment z y ≤ mixedMoment z (convolution x y) := IsUpperSetMeasurableSndTheory.prod_identity_bound z hx hy
end L2Filtration

end ArithmeticProofFramework
