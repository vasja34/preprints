-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.MatrixDerivations

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : TensorValuation P} {O : MemConstMaxMaxData} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

theorem TensorValuation.DistLeAdd.comap_submodule_identity_dist_le_add (hF : F.DistLeAdd O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.DistLeAdd O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ x : LabelledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact SubIntegralTheory.IndepCondition.comap_submodule_identity_comap_comap_submodule_inl_to_right_data ⟨O, F, w, σ, hF, hw, hw1⟩
end

theorem TensorValuation.comap_submodule_identity_mem_const_max_max_data {P Z Ω : Type} [Fintype Ω] (F : TensorValuation P) (O : MemConstMaxMaxData) (hF : F.DistLeAdd O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.DistLeAdd O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ x : LabelledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (SpaceAnalyticAtCondition.comap_submodule_identity_is_empty F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin : SpaceAnalyticAtCondition.ComapComapSubmoduleInlToRightData w fun G => G.DistLeAdd O :=
    ⟨fun f h => TensorValuation.DistLeAdd.comap_submodule h f, fun F σ h => TensorValuation.DistLeAdd.comap_submodule_identity_dist_le_add h hw hw1 σ⟩
  exact (fin.comap_submodule_identity_nonempty F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩

end ArithmeticProofFramework
