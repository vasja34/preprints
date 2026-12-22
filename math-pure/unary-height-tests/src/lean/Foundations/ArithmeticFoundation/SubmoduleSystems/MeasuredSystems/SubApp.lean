-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OrderOnSubmodules

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function
universe u


variable {R : Type} [CommRing R]

structure SubmoduleSystemSubSubmoduleData (M : SubmoduleSystem.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  subSubApp : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  hComapSubmoduleEqComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.comap t) = (ψ B).comap (arithmeticAction F t)
  matrixSubSubApp : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (arithmeticAction F t) ⊔ ψ (⊥ : M.Sub κ)

namespace SubmoduleSystemSubSubmoduleData
variable {M : SubmoduleSystem.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : SubmoduleSystemSubSubmoduleData M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem inf_eq_left_le {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.subSubApp, inf_eq_left.2 h]

theorem sub_eq_top_measured_systems : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.comap_submodule_eq_top (κ := ι) ⊥, P.hComapSubmoduleEqComap, arithmetic_action_eq_zero_matrix_action_and_direct_sum, Submodule.comap_zero]

def cardEqLinearMap : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem sub_iff_sub_app {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.cardEqLinearMap := by
  rw [← Sub.sub_eq_bot_exacts, Sub.pow_eq_enn_real,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.subSubApp P.sub_eq_top_measured_systems, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.hComapSubmoduleEqComap, Submodule.mem_comap, arithmetic_action_identity_set_like]
  rfl

abbrev W : Type u := F ⧸ P.cardEqLinearMap

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.cardEqLinearMap.mkQ.compLeft α

theorem surjective_in_proof_sub_app (α : Type) : Surjective (P.q α) := fun w => by
  choose v hvImpl using fun i => P.cardEqLinearMap.mkQ_surjective (w i)
  exact ⟨v, funext hvImpl⟩

theorem linear_map_eq_sub : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [sub_iff_sub_app, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem arithmetic_action_identity_submodule (t : Matrix κ ι R) (v : ι → F) : P.q κ (arithmeticAction F t v) = arithmeticAction P.W t (P.q ι v) := by
  funext k
  change P.cardEqLinearMap.mkQ (arithmeticAction F t v k) = _
  simp only [arithmetic_action_eq_sum, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_identity_sub_app (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, linear_map_eq_sub, sup_eq_left.2 (P.inf_eq_left_le bot_le)]

theorem iff_comap_identity_submodule {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comap_identity_sub_app, Submodule.mem_comap]

theorem iff_submodule_map_le_iff_le_comap {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comap_identity_sub_app]

theorem sub_eq_bot_sub_app : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← linear_map_eq_sub, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem sub_eq_top_sub_app : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, sub_eq_top_measured_systems, Submodule.map_top, LinearMap.range_eq_top.2 (P.surjective_in_proof_sub_app ι)]

theorem surjective_submodule_eq (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.surjective_in_proof_sub_app ι w
  simp only [Submodule.mem_inf, iff_comap_identity_submodule, P.subSubApp]

theorem comap_submodule_eq_comap_sub_app (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.comap t) = (P.φ B).comap (arithmeticAction P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.surjective_in_proof_sub_app ι w
  simp only [Submodule.mem_comap, ← arithmetic_action_identity_submodule, iff_comap_identity_submodule, P.hComapSubmoduleEqComap]

theorem arithmetic_action_identity_sub_app (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (arithmeticAction P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hvImpl, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.matrixSubSubApp t A hvImpl)
    rw [← linear_map_eq_sub, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.iff_comap_identity_submodule.2 ha, by rw [map_add, hz, add_zero, arithmetic_action_identity_submodule]⟩
  · rw [Submodule.map_le_iff_le_comap, ← comap_submodule_eq_comap_sub_app, iff_submodule_map_le_iff_le_comap]
    exact P.inf_eq_left_le (Sub.comap_submodule_iff.1 le_rfl)

theorem _root_.ArithmeticProofFramework.ElimCompMapPullTheory.direct_sum_submodules_identity_sub_app {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (directSum A B).map (arithmeticAction W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, arithmetic_action_from_cols, arithmetic_action_eq_eval, direct_sum_submodules_iff_inl_matrix_action_and_direct_sum]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem direct_sum_submodules_matrix_eq (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.directSum B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (direct_sum_submodules_identity_sub_app A.1 B.1)
  rw [e, arithmetic_action_identity_sub_app, Sub.direct_sum_submodules_eq_comap, surjective_submodule_eq, comap_submodule_eq_comap_sub_app, comap_submodule_eq_comap_sub_app, direct_sum_submodules_identity_sub_app, arithmetic_action_eq_linear_map_matrix_action_and_direct_sum, arithmetic_action_eq_linear_map_matrix_action_and_direct_sum, directSum]

theorem range_gt : SubmoduleBotMemInfMemBotMemData R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.sub_eq_bot_sub_app⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.surjective_submodule_eq A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.direct_sum_submodules_matrix_eq A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.arithmetic_action_identity_sub_app t A⟩
  aMemComap := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.comap t, P.comap_submodule_eq_comap_sub_app t B⟩

def cardIdentity : SubmoduleSystem.{u} R := SubmoduleSystem.subringLinearMap P.W _ P.range_gt

def hom : M.Hom P.cardIdentity where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.direct_sum_submodules_matrix_eq A B)
      map_inf' A B := Subtype.ext (P.surjective_submodule_eq A B)
      map_top' := Subtype.ext P.sub_eq_top_sub_app
      map_bot' := Subtype.ext P.sub_eq_bot_sub_app }
  app_map t A := Subtype.ext (P.arithmetic_action_identity_sub_app t A)
  app_comap t B := Subtype.ext (P.comap_submodule_eq_comap_sub_app t B)

theorem surjective_app : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem app_iff {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.iff_submodule_map_le_iff_le_comap

end SubmoduleSystemSubSubmoduleData
end ArithmeticProofFramework.ElimCompMapPullTheory
