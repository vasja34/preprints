-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
universe u
open FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteMassSubmoduleSystem.{u} R} {N N' : FiniteMassSubmoduleSystem.{u} R}
  (U : UltrafilterSubmoduleSystemProduct 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ideal_inclusion_bound_ideal_inclusion_identity (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.idealInclusion S ≤ U.idealInclusion T) :
    U'.idealInclusion (fun i => (φ i).app ι (S i)) ≤ U'.idealInclusion fun i => (φ i).app ι (T i) :=
  (U'.subAppUltrafilter ι).cls_iff_tendsto.2 <| ((U.subAppUltrafilter ι).cls_iff_tendsto.1 l).congr' <|
    h.mono fun i hi => (hi.rel_in_proof_finite_mass_submodule_system_sub (S i) (T i)).symm

theorem ideal_inclusion_identity_finite_mass_systems (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.idealInclusion S = U.idealInclusion T) :
    U'.idealInclusion (fun i => (φ i).app ι (S i)) = U'.idealInclusion fun i => (φ i).app ι (T i) :=
  le_antisymm (ideal_inclusion_bound_ideal_inclusion_identity U U' h e.le) (ideal_inclusion_bound_ideal_inclusion_identity U U' h e.ge)

end ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
