-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ZMemRange
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.MeasureIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def expMax (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def gaussianRealRealTaggedFunctionalRealization (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace TagMatrixIccData
variable {r : CardMonoCondition E E} (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r)
include h

theorem rel_eq_enn_real_gaussian_real_real (e : E) (b : ℝ) :
    ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussianRealRealTaggedFunctionalRealization ‖e‖ b) := by
  obtain ⟨W⟩ := IciInnerProductSpaceTheory.le_sup_right_in_proof h ρ
  rw [← IciInnerProductSpaceTheory.e_nn_real_eq_rel h, ← IciInnerProductSpaceTheory.real_identity_le_length_append_of_length_eq_zero h W, IciInnerProductSpaceTheory.gaussian_real_identity_measure_identity,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem rel_eq_enn_real_tagged_functional_realization (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.zMemRange ξ a ⟨0, 0⟩ ⊓ ρ.zMemRange η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (bivariateGaussianTail p q s a b) := by
  obtain ⟨W⟩ := IciInnerProductSpaceTheory.le_sup_right_in_proof h ρ
  have corner := L2Filtration.joint_rank_measure_ici_prod_ici (IciInnerProductSpaceTheory.existsLogCard h W ξ) (IciInnerProductSpaceTheory.existsLogCard h W η) a b
  rw [IciInnerProductSpaceTheory.measure_identity_tagged_functional_realization h W ξ η hp hq hs, IciInnerProductSpaceTheory.step_eq_read_measure_identity, IciInnerProductSpaceTheory.read_eq_rel W
      (le_inf (IciInnerProductSpaceTheory.le_sup_right_le ρ _ _ _) (IciInnerProductSpaceTheory.le_sup_right_le ρ _ _ _)) (inf_le_left.trans (IciInnerProductSpaceTheory.le_rfl_le ρ _ _ _)),
    measureTaggedFunctionalRealization, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at corner
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (IciInnerProductSpaceTheory.rel_distinct_z_mem_range h ρ ξ a 0)
    (ρ.M.rel_bound_enn_real inf_le_left _)), ← corner]
  rfl

theorem matrix_eq_mul_below_kill_ack_membership_kill_data (ξ : E) (β β' : ℝ) :
    r.matrixConvexHullPerimeters (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = expMax ‖ξ‖ β β' := by
  obtain ⟨ρ⟩ := r.hcols_matrix
  obtain ⟨W⟩ := IciInnerProductSpaceTheory.le_sup_right_in_proof h ρ
  have len := ρ.rel_eq_enn_real_high (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) fun _ : Unit => ⟨0, 0⟩
  have high : ρ.high (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩ := by
    simp [PreorderSubMonotoneTagData.high]
  have low : ρ.low (fun _ : Unit => ⟨0, 0⟩) = ρ.K ⟨0, 0⟩ := by simp [PreorderSubMonotoneTagData.low]
  rw [high, low, IciInnerProductSpaceTheory.rel_eq_enn_real_of_apply h W, IciInnerProductSpaceTheory.gaussian_real_identity_measure_identity, lintegral_map (by fun_prop) (by fun_prop)] at len
  rw [expMax, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), len]
  exact (ENNReal.toReal_ofReal (NNReal.coe_nonneg _)).symm

theorem matrix_eq_mul_tagged_functional_realization (ζ : E) (β β' : ℝ) :
    r.matrixConvexHullPerimeters (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) = expMax ‖ζ‖ β β' := by
  rw [← h.matrix_general_linear_group.matrix_eq_mul_below_kill_ack_membership_kill_data]
  refine congrArg NNReal.toReal (Eq.trans ?_ (r.tag_identity _ _ _).symm)
  congr 1
  · funext o
    cases o <;> rfl
  · funext _
    simp [Tag.existsCharZeroIsAlgClosed]

end TagMatrixIccData
end ArithmeticProofFramework.FlatRealization
