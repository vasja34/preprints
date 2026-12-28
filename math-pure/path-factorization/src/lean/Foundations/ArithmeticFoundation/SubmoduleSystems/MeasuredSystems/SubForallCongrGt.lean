-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SizeBound

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
universe u
open SubmoduleSystem
variable {R : Type} [CommRing R] {I : Type} {M : I → SubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem sub_forall_congr_gt (S : ∀ i, (M i).Sub Unit) : productSubmodulesSub (fun i => (S i).pow ι) = (productSubmodulesSub S).pow ι :=
  Sub.ext fun _ => iff_submodule_mem_i_inf_product_submodules.trans <| (forall_congr' fun _ => Sub.aeval_mem_submodule_fix_sub).trans <| forall_comm.trans <|
    (Sub.aeval_mem_submodule_fix_sub.trans (forall_congr' fun _ => iff_submodule_mem_i_inf_product_submodules)).symm

end ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
