-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GramRead
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.SubSumMatrixCases
import ArithmeticFoundation.GaussianModelRealization.GaussianModels.EvaluationOfTags

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

open TagReadTheory in
theorem single_identity_hcols_matrix (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ) {I I' : Finset BinaryIndex} (hd : Disjoint I I')
    (w : MatrixTagMatrixData r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I) ι S) (hT : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I') κ T) :
    FiniteMassSubmoduleSystem.rank (M := m.W.N) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  obtain ⟨ρ'⟩ := w.r.hcols_matrix
  obtain ⟨W⟩ : Nonempty (AddMonoidAlgebraCondition ρ' (w.A.pc PartitionPath.zero, w.B.pc PartitionPath.zero) (w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero)) :=
    prime_le_icc _ _ _ le_sup_right (by rw [ρ'.M.rel_identity, ρ'.rel_eq_enn_real_reindex]; exact ENNReal.ofReal_ne_top)
  have L := integral_identity_identity_evaluation_of_tags ρ ρ'
  obtain ⟨S', eSImpl, _, _, U, hU, dualInfiniteExistsNotMemFinset⟩ := exists_sub_read_condition_evaluation_of_tags W m h hS
  obtain ⟨T', eT, _, _, U', hU', submoduleInfiniteExistsNotMemFinset⟩ := exists_sub_read_condition W m h hT
  exact (L.rel_identity_comap_submodule (L.single_identity_comap_submodule eSImpl eT)).trans ((single_identity_eq_finrank W hU hU' dualInfiniteExistsNotMemFinset submoduleInfiniteExistsNotMemFinset).trans
    (congrArg₂ (· * ·) (L.rel_identity_comap_submodule eSImpl).symm (L.rel_identity_comap_submodule eT).symm))

theorem infinite_exists_not_mem_finset (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (MatrixTagMatrixData r I I')) : IndependentRanksMultiply PartitionPath.IsNonnegativeFiltration m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    single_identity_sub _ _ (fun S T hS hT => single_identity_hcols_matrix h m hd w S T hS hT) S T hS hT

end ArithmeticProofFramework.FlatRealization
