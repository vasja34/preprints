-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.KroneckerMatrices

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem comap_submodule_sel (e : κ ≃ ι) (X : M.Sub κ) : rank (M := M) (X.comap (selImpl R e)) = rank X := by
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl R e)]
  have h₁ : (X.comap (selImpl R e)).map (selImpl R e) = X := a_eq_b fun y => by
    simp only [sel_iff, comap_submodule_iff_order_on_submodules]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.comap (selImpl R e) ⊓ SubmoduleSystem.Sub.comap (selImpl R e) ⊥ = ⊥ := bot_unique fun x hx => sub_iff_s_identity.2 <| by
    have : x ∘ e = 0 := sub_iff_s_identity.1 (comap_submodule_iff_order_on_submodules.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, rank_bot, add_zero]

omit [Fintype κ] in
theorem iff_i_inf_le_of_finite [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem sub_inf_bot_eq {t : Matrix κ ι R} (h : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) t ⊥ = ⊥) (A : M.Sub ι) :
    rank (M := M) (A.map t) = rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A, h, inf_bot_eq, rank_bot, add_zero]

end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
