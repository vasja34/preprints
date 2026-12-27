-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ElimComp
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.AdditiveSubgroups
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.IsDisjointFromCenters

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
variable [Val] {D i x x' w s : ℕ} {p : AddMonoidAlgebraData}
theorem elim_in_proof_val_elim (h : ArithmeticAbelianHeightsValCondition D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    AddSubgroupSubmoduleCondition D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (MatrixAddSubgroup.subalgebra_in_proof_extend_supp h).elim fun S => MatrixAddSubgroup.embedding_nonempty_of_card_le_additive_subgroups S hx hs
theorem elim_in_proof_equality_gadgets (h : ArithmeticAbelianHeightsValCondition D i p x w s) (hs : w ≤ s) : AddSubgroupSubmoduleConditionElimComp D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (MatrixAddSubgroup.subalgebra_in_proof_extend_supp h).elim fun S => MatrixAddSubgroup.inl_gt_inl S hs

end ArithmeticProofFramework.DyadicCycleBound
