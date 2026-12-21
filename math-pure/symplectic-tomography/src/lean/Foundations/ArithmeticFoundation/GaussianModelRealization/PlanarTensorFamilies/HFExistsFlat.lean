-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ElimDistinctLeP
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.CardElim
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.AdjoinIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem h_f_exists_flat {F : Flat} (hF : F.IsPositivelyHomogeneous) {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : TagMatrixConditionUltrafilterRec F r) (h0 : MatrixMoveTagData r)
    {I I' : Finset BinaryIndex} (hd : Disjoint I I') : Nonempty (MatrixTagMatrixData r I I') := by
  obtain ⟨F', hF', hm⟩ := exists_flat F hF
  exact SizedPrimeCondition.IndepCondition.h_f_exists_flat ⟨hm, hF, hF', h, h0⟩ hd

end ArithmeticProofFramework.FlatRealization
