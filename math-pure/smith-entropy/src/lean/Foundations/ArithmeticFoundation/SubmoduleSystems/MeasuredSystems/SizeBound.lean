-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.ProductSubmodules
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.KillScalar
import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.ComapSubmodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem GeneratedBy.sub_eq_submodule_system {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι} (h : GeneratedBy 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.pi U ⊓ Sub.comap k ⊥).map p := (CompLeftFromRowsTheory.gen_bot_comap_submodule h).fin
end SubmoduleSystem
theorem SubmoduleSystem.Hom.size_bound {R : Type} [CommRing R] {M N P : SubmoduleSystem.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend : ∀ ι [Fintype ι], ∃ χ : N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.app_sup, hχ, hχ, hχ, ψ.app_sup]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.app_identity, hχ, hχ, hχ, ψ.app_identity]
  · change χ ι _ = _
    rw [← φ.app_eq_top, hχ, ψ.app_eq_top]
  · change χ ι _ = _
    rw [← φ.app_eq_bot, hχ, ψ.app_eq_bot]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.app_map, hχ, hχ, ψ.app_map]
  · change χ _ _ = (χ _ _).comap t
    rw [← φ.app_comap, hχ, hχ, ψ.app_comap]

end ArithmeticProofFramework
