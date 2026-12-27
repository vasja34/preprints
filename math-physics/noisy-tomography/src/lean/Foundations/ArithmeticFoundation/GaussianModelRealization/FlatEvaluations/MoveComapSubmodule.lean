-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.EqvEvalIff
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory

variable {I : Finset BinaryIndex} {j : ℕ} {g : Equiv.Perm (SampleSpace BinaryIndex)}

theorem single_identity_identity_move_comap_submodule (x : PartitionPath BinaryIndex) : singleIdentityUltrafilterRec (x.move g) = singleIdentityUltrafilterRec x := by
  have h : RenamingConditionUniformDyadicSamples (x.move g) = RenamingConditionUniformDyadicSamples x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (ElimCondition.elimInrPartitionPaths g).injective.eq_iff)
  rw [singleIdentityUltrafilterRec, singleIdentityUltrafilterRec, h]

private theorem univ_identity_move_comap_submodule {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : UniformDyadicSample I j ≃ UniformDyadicSample I j}
  (he : ∀ (Y : SamplePartition BinaryIndex) ω ω', (e ω).lab (Y.move g) = (e ω').lab (Y.move g) ↔ ω.lab Y = ω'.lab Y)
include he

theorem move_identity_flat_evaluations (Y : SamplePartition BinaryIndex) : logUnivUniformDyadicSamples (Y.move g) I j = logUnivUniformDyadicSamples Y I j := by
  rw [logUnivUniformDyadicSamples, logUnivUniformDyadicSamples, ← univ_identity_move_comap_submodule (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem move_identity_move_comap_submodule (x : PartitionPath BinaryIndex) : ioiLogUniv (x.move g) I j = ioiLogUniv x I j := by
  simp only [ioiLogUniv, PartitionPath.move, move_identity_flat_evaluations he]

theorem move_comap_submodule (x : PartitionPath BinaryIndex) : ((cMFieldPropertiesUltrafilterRec I j (x.move g)).comapSubmodule e).Eqv (cMFieldPropertiesUltrafilterRec I j x) := by
  have hw : ((cMFieldPropertiesPlanarTensorFamilies I j (x.move g) (singleIdentityUltrafilterRec x)).comapSubmodule e).finsuppStrictBound = (cMFieldPropertiesPlanarTensorFamilies I j x (singleIdentityUltrafilterRec x)).finsuppStrictBound :=
    congrArg Neg.neg (move_identity_move_comap_submodule he x)
  rw [cMFieldPropertiesUltrafilterRec, cMFieldPropertiesUltrafilterRec, single_identity_identity_move_comap_submodule]
  refine ⟨FlatRecTheory.z_x_condition_polynomial_matrix_congruence ((FlatRecTheory.rec_gt_eqv_eval_iff ..).comap_submodule e) (FlatRecTheory.rec_gt_eqv_eval_iff ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    FlatRecTheory.z_x_condition_polynomial_matrix_congruence (FlatRecTheory.rec_gt_eqv_eval_iff ..) ((FlatRecTheory.rec_gt_eqv_eval_iff ..).comap_submodule e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory
