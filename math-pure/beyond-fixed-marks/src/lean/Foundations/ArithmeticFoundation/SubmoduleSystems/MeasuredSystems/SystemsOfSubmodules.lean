-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.MatrixActionAndDirectSum

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure SubmoduleSystem (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [addCommGroup : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (arithmeticAction W t) ∈ D κ
  comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (arithmeticAction W t) ∈ D ι
attribute [instance] SubmoduleSystem.addCommGroup SubmoduleSystem.mod

namespace SubmoduleSystem
variable {R : Type} [CommRing R] (M : SubmoduleSystem.{u} R)
theorem cone_in_proof_systems_of_submodules (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.comap_mem (ι := ι) (κ := ι) 0 (M.bot_mem ι)
  convert h using 1
  ext x; simp [arithmeticAction, funext_iff]
theorem direct_sum_submodules_membership_systems_of_submodules {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    directSum A B ∈ M.D (ι ⊕ κ) := by
  simpa [directSum] using M.inf_mem (M.comap_mem (selImpl R Sum.inl) hA) (M.comap_mem (selImpl R Sum.inr) hB)
theorem lim_inf_mem {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)} (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.cone_in_proof_systems_of_submodules ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.cone_in_proof_systems_of_submodules ι⟩
  le_top _ := (le_top : _ ≤ (⊤ : Submodule R (ι → M.W)))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := (bot_le : (⊥ : Submodule R (ι → M.W)) ≤ _)
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (arithmeticAction M.W t), M.map_mem t A.2⟩
def Sub.comap (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (arithmeticAction M.W t), M.comap_mem t B.2⟩
def Sub.directSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) := ⟨ArithmeticProofFramework.directSum A.1 B.1, M.direct_sum_submodules_membership_systems_of_submodules A.2 B.2⟩
theorem comap_membership {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.lim_inf_mem fun j => by simpa using M.comap_mem (selImpl R fun i => (i, j)) (A j).2
def Sub.pi {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), comap_membership A⟩
theorem comap_linear_map (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.lim_inf_mem fun i => by
    have h := M.comap_mem (selImpl R fun _ : Unit => i) U.2
    rw [arithmetic_action_eq_linear_map_matrix_action_and_direct_sum] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), comap_linear_map ι U⟩
def Sub.columnImage (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : SubmoduleSystem.{u} R) (N : SubmoduleSystem.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  app_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  app_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B, app ι (B.comap t) = (app κ B).comap t
structure RealZMODCondition (M : SubmoduleSystem.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι}, le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.comap t) (B.comap t)
end SubmoduleSystem
namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R}
inductive GeneratedBy (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → GeneratedBy 𝒰 Unit U
  | bot (ι) [Fintype ι] : GeneratedBy 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : GeneratedBy 𝒰 ι A → GeneratedBy 𝒰 ι B → GeneratedBy 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : GeneratedBy 𝒰 ι A → GeneratedBy 𝒰 ι B → GeneratedBy 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : GeneratedBy 𝒰 ι A → GeneratedBy 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : GeneratedBy 𝒰 κ B → GeneratedBy 𝒰 ι (B.comap t)
end SubmoduleSystem
structure SubmoduleSystem.Action {R : Type} [CommRing R] (G : Type) [Group G] (M : SubmoduleSystem.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure SubmoduleBotMemInfMemBotMemData (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (arithmeticAction W t) ∈ D κ
  aMemComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (arithmeticAction W t) ∈ D ι
@[reducible] def SubmoduleSystem.subringLinearMap {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : SubmoduleBotMemInfMemBotMemData R W D) : SubmoduleSystem.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  comap_mem := h.aMemComap

end ArithmeticProofFramework
