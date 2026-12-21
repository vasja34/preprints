-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.StrictMonoGtStep
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.DistanceUnderScaling
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.DistIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
theorem icc_have_i : IsCompleteCAT0 (L2Filtration L) := IntegralMapAemeasurableTheory.icc_have_i
instance : IsCompleteCAT0 (L2Filtration L) := icc_have_i
theorem eval_iff_eq_x (x : L2Filtration L) : dilate 1 x = x := by ext a; simp [z_mod_eq_cone]
theorem eval_iff_identity_add_identity (s t : ℝ≥0) (x : L2Filtration L) : dilate (s * t) x = dilate s (dilate t x) := IntegralMapAemeasurableTheory.eval_iff_identity_add_identity s t x
theorem eval_iff_eq_const (x : L2Filtration L) : dilate 0 x = const 0 := by ext a; simp [z_mod_eq_cone]
theorem dist_identity_top_comap_bound_const_data (t : ℝ≥0) (x y : L2Filtration L) : dist (dilate t x) (dilate t y) = t * dist x y := IntegralMapAemeasurableTheory.dist_identity_top_comap_bound_const_data t x y
theorem dist_identity_top_comap_bound_const_data_l2_filtrations (s t : ℝ≥0) (x : L2Filtration L) :
    dist (dilate s x) (dilate t x) = |(s:ℝ) - t| * dist x (const 0) := IntegralMapAemeasurableTheory.dist_identity_top_comap_bound_const_data_l2_filtrations s t x
instance : RadialMetricAction (L2Filtration L) where
  zero := const 0
  smul := dilate
  one_smul := eval_iff_eq_x
  mul_smul := eval_iff_identity_add_identity
  zero_smul' := eval_iff_eq_const
  dist_smul_eq_mul := dist_identity_top_comap_bound_const_data
  dist_smul_smul_eq_abs_sub := dist_identity_top_comap_bound_const_data_l2_filtrations
theorem const_identity_top_comap_bound_const_data : (0 : L2Filtration L) = const 0 := rfl
theorem arithmetic_action_left_mul_matrix (t : ℝ≥0) (x : L2Filtration L) : t • x = dilate t x := rfl
theorem step_eq_bot (a : ℝ) : (0 : L2Filtration L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl
theorem step_bound_in_proof {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (a : ℝ) : (t • x).step a = x.step (a / t) := ite_eq_right ht
open RadialMetricAction
def IsOpposite (x x' : L2Filtration L) : Prop := x ⊞₂ x' = 0
def PairingsCancelAt (x x' : L2Filtration L) (S : L) : Prop := conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement S) x' = 0
def PairingsCancelOnSteps (x x' z : L2Filtration L) : Prop := ∀ a, PairingsCancelAt x x' (z.step a)
structure TopComapBoundConstData {J : Type} (x x' : J → L2Filtration L) : Prop where
  top_in_proof : ∀ j, IsOpposite (x j) (x' j)
  comapBound : ∀ i j, PairingsCancelOnSteps (x i) (x' i) (x j) ∧ PairingsCancelOnSteps (x i) (x' i) (x' j)
end L2Filtration

end ArithmeticProofFramework
