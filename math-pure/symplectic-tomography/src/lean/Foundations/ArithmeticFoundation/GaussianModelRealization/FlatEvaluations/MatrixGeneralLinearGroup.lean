-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GramRead
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.TagKroneckerMap

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {I I' : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem single_identity_eqv_eval_iff (hx : x.IsFinitelySupportedFiltration) : RenamingConditionUniformDyadicSamples x (singleIdentityUltrafilterRec x) := FlatRecTheory.single_identity_eqv_eval_iff hx
theorem e_inclusion {E : Finset ℝ} (h : RenamingConditionUniformDyadicSamples x E) : singleIdentityUltrafilterRec x ⊆ E := FlatRecTheory.e_inclusion h
theorem aeval_iff_eqv_eval_iff : (cMFieldPropertiesUltrafilterRec I j PartitionPath.zero).MvPolynomialLenData := FlatRecTheory.aeval_iff_eqv_eval_iff
theorem eqv_eval_iff (hx : x.IsFinitelySupportedFiltration) {y : ℝ} (hy : 0 ≤ y) : (cMFieldPropertiesUltrafilterRec I j (aevalIffEvalIff x y)).Eqv ((cMFieldPropertiesUltrafilterRec I j x).evalIff y) :=
  FlatRecTheory.eqv_eval_iff hx hy
theorem eqv_in_proof_eqv_eval_iff : (cMFieldPropertiesUltrafilterRec I j x).matrixGeneralLinearGroup.Eqv (cMFieldPropertiesUltrafilterRec I j x) := FlatRecTheory.eqv_in_proof_eqv_eval_iff
theorem tendsto_gt_at_top_eqv_eval_iff (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : Tendsto (fun j => (cMFieldPropertiesUltrafilterRec I j x).idealMembership) atTop (𝓝 0) :=
  FlatRecTheory.tendsto_gt_at_top_eqv_eval_iff I x
theorem at_top_le_b (F : Flat) {x y : PartitionPath BinaryIndex} (hx : TagCondition I x) (hy : TagCondition I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (evalEqZero s (cMFieldPropertiesUltrafilterRec I j y) (cMFieldPropertiesUltrafilterRec I j x)).ex F s ≤ B := FlatRecTheory.at_top_le_b F hx hy hs

theorem at_top_in_proof_sign_identity_witt_vector_condition (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2) (ha : ∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (adjoinIdentity 1 (fun k => (cMFieldPropertiesUltrafilterRec (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (cMFieldPropertiesUltrafilterRec (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (adjoinIdentity 1 (fun k => ((cMFieldPropertiesUltrafilterRec I j (b k).c.1).mul (cMFieldPropertiesUltrafilterRec I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((cMFieldPropertiesUltrafilterRec I j (a i).c.1).mul (cMFieldPropertiesUltrafilterRec I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := FlatRecTheory.at_top_in_proof_sign_identity_witt_vector_condition F hd b a m hb ha hη

theorem exists_ultrafilter_of_le (F : Flat) : ∃ r, TagMatrixConditionUltrafilterRec F r ∧ r.LocSubmoduleConditionScalarSubmoduleMaps := FlatRecTheory.exists_ultrafilter_of_le F

theorem TagMatrixConditionUltrafilterRec.matrix_general_linear_group {F F' : Flat} (hm : ExpMulCondition F F') {r} (h : TagMatrixConditionUltrafilterRec F r) : TagMatrixConditionUltrafilterRec F' r.matrixGeneralLinearGroup :=
  FlatRecTheory.tag_transpose_tag_kronecker_map hm h

end ArithmeticProofFramework.FlatRealization
