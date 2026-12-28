-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OrderOnSubmodules
import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.ToFunMapAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem sub_gt_product_submodules {I : Type} (M : I → SubmoduleSystem.{u} R) : SubmoduleBotMemInfMemBotMemData R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (CompLeftFromRowsTheory.arithmetic_action_identity_to_fun_map_add t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((CompLeftFromRowsTheory.arithmetic_action_identity_to_fun_map_add t (fun k i => y i k) i).trans (e i)) k⟩
  aMemComap := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).comap t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [CompLeftFromRowsTheory.arithmetic_action_identity_to_fun_map_add, Sub.submodule_system_iff_arithmetic_action]
def productSubmodules {I : Type} (M : I → SubmoduleSystem.{u} R) : SubmoduleSystem.{u} R := subringLinearMap (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (sub_gt_product_submodules M)
def submoduleQuotientProductSubmodules (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem add_mem_submodule_quotient (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ submoduleQuotientProductSubmodules A B S) (hy : y ∈ submoduleQuotientProductSubmodules A B S) : x + y ∈ submoduleQuotientProductSubmodules A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem zero_mem_submodule_quotient (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ submoduleQuotientProductSubmodules A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem submodule_quotient_membership (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ submoduleQuotientProductSubmodules A B S) : c • x ∈ submoduleQuotientProductSubmodules A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def submoduleProductSubmodules (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := submoduleQuotientProductSubmodules A B S
  add_mem' := add_mem_submodule_quotient A B S
  zero_mem' := zero_mem_submodule_quotient A B S
  smul_mem' := submodule_quotient_membership A B S
section appMeasuredSystems
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem submodule_eq_comap_product_submodules (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleProductSubmodules A B S = CompLeftFromRowsTheory.aevalEqZeroIccSub (CompLeftFromRowsTheory.toFunMapAddMeasuredSystems A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem surjective_comap (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  CompLeftFromRowsTheory.surjective_comp_left (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem submodule_iff_product_submodules {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    submoduleProductSubmodules A B S ≤ submoduleProductSubmodules A B T ↔ S ≤ T := by
  rw [submodule_eq_comap_product_submodules, submodule_eq_comap_product_submodules, CompLeftFromRowsTheory.valuation_le_one_icc_sub (CompLeftFromRowsTheory.injective_in_proof_to_fun_map_add _) (surjective_comap A B ι)]
omit [Fintype κ] in
private theorem submodule_identity_comap (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleProductSubmodules A B (S ⊓ T) = submoduleProductSubmodules A B S ⊓ submoduleProductSubmodules A B T := by
  rw [submodule_eq_comap_product_submodules, submodule_eq_comap_product_submodules, submodule_eq_comap_product_submodules, CompLeftFromRowsTheory.above_identity_icc_sub (CompLeftFromRowsTheory.injective_in_proof_to_fun_map_add _)]
omit [Fintype κ] in
private theorem submodule_identity_private (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleProductSubmodules A B (S ⊔ T) = submoduleProductSubmodules A B S ⊔ submoduleProductSubmodules A B T := by
  simp only [submodule_eq_comap_product_submodules, CompLeftFromRowsTheory.above_identity (surjective_comap A B ι)]
omit [Fintype κ] in
private theorem submodule_iff_measured_systems {x : ι × κ → M.W} : x ∈ submoduleProductSubmodules A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem iff_submodule_system_submodule (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ submoduleProductSubmodules A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem sub_iff_comap_submodule_eq_direct_sum [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.pi fun _ : ι => A).comap (selImpl R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.comap_submodule_iff_order_on_submodules.trans Sub.submodule_system_iff
private theorem submodule_in_proof_measured_systems [Fintype ι] :
    submoduleProductSubmodules A B (ι := ι) ⊤ = ((Sub.pi fun _ : ι => A).comap (selImpl R Prod.swap)).1 :=
  Submodule.ext fun _ => (submodule_iff_measured_systems A B).trans (sub_iff_comap_submodule_eq_direct_sum A).symm
private theorem submodule_in_proof_product_submodules [Fintype ι] (hBA : B ≤ A) :
    submoduleProductSubmodules A B (ι := ι) ⊥ = ((Sub.pi fun _ : ι => B).comap (selImpl R Prod.swap)).1 :=
  Submodule.ext fun _ => (iff_submodule_system_submodule A B hBA).trans (sub_iff_comap_submodule_eq_direct_sum B).symm
open Classical in
private theorem submodule_identity_product_submodules [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleProductSubmodules A B (S.map (arithmeticAction _ t)) =
      (submoduleProductSubmodules A B S).map (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ submoduleProductSubmodules A B ⊥ := by
  simp only [submodule_eq_comap_product_submodules]
  exact CompLeftFromRowsTheory.sub_identity_icc_sub (surjective_comap A B ι) (CompLeftFromRowsTheory.arithmetic_action_eq_comp_left _ t) (CompLeftFromRowsTheory.arithmetic_action_identity_comp_left_from_rows_theory _ t) S
open Classical in
private theorem submodule_identity_matrix [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleProductSubmodules A B (S.comap (arithmeticAction _ t)) =
      (submoduleProductSubmodules A B S).comap (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ submoduleProductSubmodules A B ⊤ := by
  simp only [submodule_eq_comap_product_submodules]
  exact CompLeftFromRowsTheory.comap_identity_to_fun_map_add (CompLeftFromRowsTheory.injective_in_proof_to_fun_map_add _) (CompLeftFromRowsTheory.arithmetic_action_eq_comp_left _ t) (CompLeftFromRowsTheory.arithmetic_action_identity_comp_left_from_rows_theory _ t) S
omit [Fintype κ] in
private theorem submodule_identity_measured_systems (X : Submodule R (ι × κ → M.W)) :
    ∃ S, submoduleProductSubmodules A B S = X ⊓ submoduleProductSubmodules A B ⊤ ⊔ submoduleProductSubmodules A B ⊥ := by
  simp only [submodule_eq_comap_product_submodules]
  exact ⟨_, CompLeftFromRowsTheory.comap_eq_bot X⟩
end appMeasuredSystems
theorem comap_gt_submodule (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleBotMemInfMemBotMemData R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | submoduleProductSubmodules A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], submoduleProductSubmodules A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [submodule_in_proof_measured_systems]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], submoduleProductSubmodules A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [submodule_in_proof_product_submodules A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact submodule_identity_comap A B _ _ ▸ M.inf_mem hS hT
  · exact submodule_identity_private A B _ _ ▸ M.sup_mem hS hT
  · exact submodule_identity_product_submodules A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact submodule_identity_matrix A B t _ ▸ M.inf_mem (M.comap_mem _ hS) (top _)
def sNeMass (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleSystem.{u} R :=
  subringLinearMap (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | submoduleProductSubmodules A B S ∈ M.D (ι × κ)}) (comap_gt_submodule A B hBA)
def productSubmodulesSub {I : Type} {M : I → SubmoduleSystem.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (productSubmodules M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section appProductSubmodules
variable {I : Type} {N : I → SubmoduleSystem.{u} R}
omit [Fintype ι] in
theorem iff_submodule_mem_i_inf_product_submodules {S : ∀ i, (N i).Sub ι} {x} : x ∈ (productSubmodulesSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem sub_iff_product_submodules (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (productSubmodulesSub S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => iff_submodule_mem_i_inf_product_submodules.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem bijective_sub : Function.Bijective (productSubmodulesSub : (∀ i, (N i).Sub ι) → (productSubmodules N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => iff_submodule_mem_i_inf_product_submodules.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := sub_iff_product_submodules i x
  rw [← hy, ← hy, e]
theorem iff_sub_iff_sub {S T : ∀ i, (N i).Sub ι} : productSubmodulesSub S ≤ productSubmodulesSub T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => iff_submodule_mem_i_inf_product_submodules.2 fun i => h i (iff_submodule_mem_i_inf_product_submodules.1 hx i)⟩
  obtain ⟨y, hy⟩ := sub_iff_product_submodules i x
  exact (hy T).1 (h ((hy S).2 hx))
private def productOrderIso : (∀ i, (N i).Sub ι) ≃o (productSubmodules N).Sub ι := ⟨Equiv.ofBijective productSubmodulesSub bijective_sub, iff_sub_iff_sub⟩
theorem map_inf_sub_eq (S T : ∀ i, (N i).Sub ι) : productSubmodulesSub (S ⊓ T) = productSubmodulesSub S ⊓ productSubmodulesSub T := productOrderIso.map_inf S T
theorem map_sup_sub_eq (S T : ∀ i, (N i).Sub ι) : productSubmodulesSub (S ⊔ T) = productSubmodulesSub S ⊔ productSubmodulesSub T := productOrderIso.map_sup S T
theorem sub_eq_top_product_submodules : productSubmodulesSub (⊤ : ∀ i, (N i).Sub ι) = ⊤ := productOrderIso.map_top
theorem sub_eq_bot_product_submodules : productSubmodulesSub (⊥ : ∀ i, (N i).Sub ι) = ⊥ := productOrderIso.map_bot
theorem sub_theore_gt (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : productSubmodulesSub (fun i => (S i).map t) = (productSubmodulesSub S).map t := by
  refine Sub.ext fun x => iff_submodule_mem_i_inf_product_submodules.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, iff_submodule_mem_i_inf_product_submodules.2 hy,
      funext fun k => funext fun i => congrFun ((CompLeftFromRowsTheory.arithmetic_action_identity_to_fun_map_add t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, iff_submodule_mem_i_inf_product_submodules.1 hy i, (CompLeftFromRowsTheory.arithmetic_action_identity_to_fun_map_add t y i).symm⟩
theorem comap_submodule_identity_measured_systems (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    productSubmodulesSub (fun i => (S i).comap t) = (productSubmodulesSub S).comap t :=
  Sub.ext fun x => iff_submodule_mem_i_inf_product_submodules.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (CompLeftFromRowsTheory.arithmetic_action_identity_to_fun_map_add t x i).symm)).trans (Sub.submodule_system_iff_arithmetic_action.trans iff_submodule_mem_i_inf_product_submodules).symm
def productComponent (A : (productSubmodules N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem product_submodules_components (A : (productSubmodules N).Sub ι) : productSubmodulesSub (productComponent A) = A :=
  Sub.ext fun x => iff_submodule_mem_i_inf_product_submodules.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem s_identity_product_submodules (S : ∀ i, (N i).Sub ι) : productComponent (productSubmodulesSub S) = S := bijective_sub.1 (product_submodules_components _)
def Hom.productHom (φ : ∀ i, M.Hom (N i)) : M.Hom (productSubmodules N) where
  app ι _ :=
    { toFun A := productSubmodulesSub fun i => (φ i).app ι A
      map_sup' A B := by rw [← map_sup_sub_eq]; congr; funext i; exact (φ i).app_sup A B
      map_inf' A B := by rw [← map_inf_sub_eq]; congr; funext i; exact (φ i).app_identity A B
      map_top' := by rw [← sub_eq_top_product_submodules]; congr; funext i; exact (φ i).app_eq_top
      map_bot' := by rw [← sub_eq_bot_product_submodules]; congr; funext i; exact (φ i).app_eq_bot }
  app_map t A := (congrArg productSubmodulesSub (funext fun i => (φ i).app_map t A)).trans (sub_theore_gt t _)
  app_comap t A := (congrArg productSubmodulesSub (funext fun i => (φ i).app_comap t A)).trans (comap_submodule_identity_measured_systems t _)
theorem Hom.product_submodules_eq_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.productHom φ).app ι A = productSubmodulesSub fun i => (φ i).app ι A := rfl
theorem exists_component_hom (i : I) : ∃ φ : (productSubmodules N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (productSubmodulesSub S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => productComponent A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (s_identity_product_submodules S) i⟩
  · rw [← product_submodules_components A, ← product_submodules_components B, ← map_sup_sub_eq]
    simp only [s_identity_product_submodules, Pi.sup_apply]
  · rw [← product_submodules_components A, ← product_submodules_components B, ← map_inf_sub_eq]
    simp only [s_identity_product_submodules, Pi.inf_apply]
  · rw [← sub_eq_top_product_submodules]
    exact congrFun (s_identity_product_submodules _) i
  · rw [← sub_eq_bot_product_submodules]
    exact congrFun (s_identity_product_submodules _) i
  · change productComponent (A.map t) i = (productComponent A i).map t
    rw [← product_submodules_components A, ← sub_theore_gt, s_identity_product_submodules, s_identity_product_submodules]
  · change productComponent (A.comap t) i = (productComponent A i).comap t
    rw [← product_submodules_components A, ← comap_submodule_identity_measured_systems, s_identity_product_submodules, s_identity_product_submodules]
end appProductSubmodules
section Matrix2g
variable {A B : M.Sub κ} {hBA : B ≤ A}
def subProductSubmodules (S : (sNeMass A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨submoduleProductSubmodules A B S.1, S.2⟩
def Sub.mvPolynomialIffEval (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.pi fun _ : ι => A).comap (selImpl R Prod.swap)
theorem Sub.sub_iff_comap_submodule_eq_direct_sum {A : M.Sub κ} {x} : x ∈ (A.mvPolynomialIffEval ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.comap_submodule_iff_order_on_submodules.trans Sub.submodule_system_iff
theorem iff_submodule_iff_sub {S T : (sNeMass A B hBA).Sub ι} : subProductSubmodules S ≤ subProductSubmodules T ↔ S ≤ T := submodule_iff_product_submodules A B
theorem subtype_submodule_identity_eq_product_submodules (S T : (sNeMass A B hBA).Sub ι) : subProductSubmodules (S ⊓ T) = subProductSubmodules S ⊓ subProductSubmodules T :=
  Subtype.ext (submodule_identity_comap A B S.1 T.1)
theorem subtype_submodule_identity_eq_measured_systems (S T : (sNeMass A B hBA).Sub ι) : subProductSubmodules (S ⊔ T) = subProductSubmodules S ⊔ subProductSubmodules T :=
  Subtype.ext (submodule_identity_private A B S.1 T.1)
theorem sub_identity_product_submodules : subProductSubmodules (⊤ : (sNeMass A B hBA).Sub ι) = A.mvPolynomialIffEval ι := Subtype.ext (submodule_in_proof_measured_systems A B)
theorem sub_identity_measured_systems : subProductSubmodules (⊥ : (sNeMass A B hBA).Sub ι) = B.mvPolynomialIffEval ι := Subtype.ext (submodule_in_proof_product_submodules A B hBA)
open Classical in
theorem matrix_identity_product_submodules {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sNeMass A B hBA).Sub ι) :
    subProductSubmodules (S.map t) = (subProductSubmodules S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.mvPolynomialIffEval ι' :=
  Subtype.ext ((submodule_identity_product_submodules A B t S.1).trans (congrArg _ (submodule_in_proof_product_submodules A B hBA)))
open Classical in
theorem comap_submodule_identity_product_submodules {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sNeMass A B hBA).Sub ι') :
    subProductSubmodules (S.comap t) = (subProductSubmodules S).comap (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.mvPolynomialIffEval ι :=
  Subtype.ext ((submodule_identity_matrix A B t S.1).trans (congrArg _ (submodule_in_proof_measured_systems A B)))
theorem exists_sub_product_submodules (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (sNeMass A B hBA).Sub ι, subProductSubmodules S = X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι := by
  obtain ⟨S, hS⟩ := submodule_identity_measured_systems A B X.1
  rw [submodule_in_proof_measured_systems, submodule_in_proof_product_submodules A B hBA] at hS
  have mem : submoduleProductSubmodules A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def subSNeMass (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (sNeMass A B hBA).Sub ι := (exists_sub_product_submodules hBA X).choose
theorem exists_sub_injective_eq (X : M.Sub (ι × κ)) : subProductSubmodules (subSNeMass hBA X) = X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι :=
  (exists_sub_product_submodules hBA X).choose_spec
private theorem injective_sub_product_submodules : Function.Injective (subProductSubmodules : (sNeMass A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (iff_submodule_iff_sub.1 e.le) (iff_submodule_iff_sub.1 e.ge)
private theorem x_identity_product_submodules {X : M.Sub (ι × κ)} (hB : B.mvPolynomialIffEval ι ≤ X) (hA : X ≤ A.mvPolynomialIffEval ι) :
    subProductSubmodules (subSNeMass hBA X) = X := by rw [exists_sub_injective_eq, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem sub_identity_bot_le_le (S : (sNeMass A B hBA).Sub ι) : B.mvPolynomialIffEval ι ≤ subProductSubmodules S :=
  sub_identity_measured_systems.ge.trans (iff_submodule_iff_sub.2 bot_le)
private theorem le_top_sub_identity_le (S : (sNeMass A B hBA).Sub ι) : subProductSubmodules S ≤ A.mvPolynomialIffEval ι :=
  (iff_submodule_iff_sub.2 le_top).trans sub_identity_product_submodules.le
theorem sup_le_sup_right_inf_le_inf_right_le {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : subSNeMass hBA X ≤ subSNeMass hBA Y :=
  iff_submodule_iff_sub.1 (by rw [exists_sub_injective_eq, exists_sub_injective_eq]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.app_identity_product_submodules {N : SubmoduleSystem.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.mvPolynomialIffEval ι) = (φ.app κ A).mvPolynomialIffEval ι := by rw [Sub.mvPolynomialIffEval, φ.app_comap, φ.app_eq_sub, Sub.mvPolynomialIffEval]
theorem Hom.tag_eq_mul {N : SubmoduleSystem.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (sNeMass A B hBA).Hom (sNeMass A' B' h'),
      ∀ ι [Fintype ι] S, subProductSubmodules (ψ.app ι S) = φ.app _ (subProductSubmodules S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (sNeMass A B hBA).Sub ι), ∃ T : (sNeMass _ _ h').Sub ι, subProductSubmodules T = φ.app _ (subProductSubmodules S) :=
    fun ι _ S => ⟨_, x_identity_product_submodules ((φ.app_identity_product_submodules B).ge.trans (φ.mono (sub_identity_bot_le_le S)))
      ((φ.mono (le_top_sub_identity_le S)).trans (φ.app_identity_product_submodules A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => injective_sub_product_submodules ?_⟩,
    fun S T => injective_sub_product_submodules ?_⟩, injective_sub_product_submodules ?_, injective_sub_product_submodules ?_⟩,
    fun t S => injective_sub_product_submodules ?_, fun t S => injective_sub_product_submodules ?_⟩, lift⟩
  · simp only [lift, subtype_submodule_identity_eq_measured_systems, app_sup]
  · simp only [lift, subtype_submodule_identity_eq_product_submodules, app_identity]
  · simp only [lift, sub_identity_product_submodules, app_identity_product_submodules]
  · simp only [lift, sub_identity_measured_systems, app_identity_product_submodules]
  · refine (lift _ _).trans ?_
    rw [matrix_identity_product_submodules, matrix_identity_product_submodules, app_sup, φ.app_map, app_identity_product_submodules]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [comap_submodule_identity_product_submodules, comap_submodule_identity_product_submodules, app_identity, φ.app_comap, app_identity_product_submodules]
    exact congrArg (fun X => Sub.comap _ X ⊓ _) (lift _ S).symm
theorem Action.tag_eq_mul {G : Type} [Group G] (a : Action G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : Action G (sNeMass A B hBA),
      ∀ g ι [Fintype ι] S, subProductSubmodules ((b.hom g).app ι S) = (a.hom g).app _ (subProductSubmodules S) := by
  choose ψ hψ using fun g => (a.hom g).tag_eq_mul hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => injective_sub_product_submodules ?_, fun g h ι _ S => injective_sub_product_submodules ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end Matrix2g
theorem Hom.app_identity_submodule_system {I : Type} {N N' : I → SubmoduleSystem.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (productSubmodules N).Hom (productSubmodules N'), ∀ ι [Fintype ι] S, Φ.app ι (productSubmodulesSub S) = productSubmodulesSub fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => exists_component_hom (N := N) i
  exact ⟨Hom.productHom fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.product_submodules_eq_app, Hom.app_identity_order_on_submodules, hπ]⟩
end SubmoduleSystem

end ArithmeticProofFramework
