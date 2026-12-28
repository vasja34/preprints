-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Matrix
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.MvPolynomialIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem PreorderMatrixColTagData.hcols_matrix {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) : Nonempty (PreorderSubMonotoneTagData r) :=
  PreorderBlockTheory.ultrafilter_at_top r fun _ _ => PreorderBlockTheory.hcols_matrix_matrix _

end ArithmeticProofFramework.FlatRealization
