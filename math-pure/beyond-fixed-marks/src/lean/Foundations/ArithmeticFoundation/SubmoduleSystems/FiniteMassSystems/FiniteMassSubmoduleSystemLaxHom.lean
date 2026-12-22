-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiltrationIsometry
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubSubmoduleSystem
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
theorem rel_gt_finite_mass_submodule_system_lax_hom (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem M.toSubmoduleSystem fun A B => c * M.rel A B :=
  MapRelIffMapInfTheory.rel_gt_finite_mass_submodule_system_lax_hom M.toMeasuredSubmoduleSystem c
theorem rel_gt_finite_mass_systems (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    StrictSubRelRelMapDataMeasuredSubmoduleSystem (MeasuredSubmoduleSystem.subringLinearMap M.toSubmoduleSystem (fun A B => c * M.rel A B) (rel_gt_finite_mass_submodule_system_lax_hom M c)) :=
  MapRelIffMapInfTheory.rel_gt_finite_mass_systems M c hc _
def tendstoDistinct (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : FiniteMassSubmoduleSystem.{u} R :=
  FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap M.toSubmoduleSystem (fun A B => c * M.rel A B) (rel_gt_finite_mass_submodule_system_lax_hom M c)) (rel_gt_finite_mass_systems M c hc)
theorem tendsto_distinct_enn_real (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    rank (M := M.tendstoDistinct c hc) S = c * rank S := ENNReal.toReal_mul
end FiniteMassSubmoduleSystem

namespace CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{u} R) {κ : Type} [Fintype κ] (A B : M.toSubmoduleSystem.Sub κ) (hBA : B ≤ A)
theorem submodule_system_gt_rel_finite_mass_systems : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (SubmoduleSystem.sNeMass A B hBA) fun S T =>
    M.rel (⟨SubmoduleSystem.submoduleProductSubmodules A B S.1, S.2⟩ : M.toSubmoduleSystem.Sub (_ × κ)) ⟨SubmoduleSystem.submoduleProductSubmodules A B T.1, T.2⟩ :=
  MapRelIffMapInfTheory.submodule_system_gt_rel_finite_mass_systems M.toMeasuredSubmoduleSystem A B hBA
theorem submodule_system_gt_rel_measured_submodule_system (h : M.rel A B ≠ ∞) : StrictSubRelRelMapDataMeasuredSubmoduleSystem (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.sNeMass A B hBA) (fun S T =>
    M.rel (⟨SubmoduleSystem.submoduleProductSubmodules A B S.1, S.2⟩ : M.toSubmoduleSystem.Sub (_ × κ)) ⟨SubmoduleSystem.submoduleProductSubmodules A B T.1, T.2⟩) (submodule_system_gt_rel_finite_mass_systems M A B hBA)) :=
  MapRelIffMapInfTheory.submodule_system_gt_rel_measured_submodule_system M A B hBA h _
def sNeMass (h : M.rel A B ≠ ∞) : FiniteMassSubmoduleSystem.{u} R := FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.sNeMass A B hBA) (fun S T =>
    M.rel (⟨SubmoduleSystem.submoduleProductSubmodules A B S.1, S.2⟩ : M.toSubmoduleSystem.Sub (_ × κ)) ⟨SubmoduleSystem.submoduleProductSubmodules A B T.1, T.2⟩) (submodule_system_gt_rel_finite_mass_systems M A B hBA))
  (submodule_system_gt_rel_measured_submodule_system M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.sNeMass A B hBA h).Sub ι) : M.toSubmoduleSystem.Sub (ι × κ) := SubmoduleSystem.subProductSubmodules (hBA := hBA) S
def finrankBound (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toSubmoduleSystem.Sub (ι × κ)) : (M.sNeMass A B hBA h).Sub ι := SubmoduleSystem.subSNeMass hBA X
theorem rel_identity_finite_mass_systems (S T : (M.sNeMass A B hBA h).Sub ι) : (M.sNeMass A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem lift_iff {S T : (M.sNeMass A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := SubmoduleSystem.iff_submodule_iff_sub
theorem injective_gt_commute : Function.Injective (lift : (M.sNeMass A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (lift_iff.1 e.le) (lift_iff.1 e.ge)
theorem infinite_place_eq_finrank (S T : (M.sNeMass A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T := SubmoduleSystem.subtype_submodule_identity_eq_product_submodules S T
theorem lift_identity_congr_arg (S T : (M.sNeMass A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T := SubmoduleSystem.subtype_submodule_identity_eq_measured_systems S T
theorem lift_eq_cast_succ : lift (⊤ : (M.sNeMass A B hBA h).Sub ι) = A.mvPolynomialIffEval ι := SubmoduleSystem.sub_identity_product_submodules
theorem lift_eq_succ : lift (⊥ : (M.sNeMass A B hBA h).Sub ι) = B.mvPolynomialIffEval ι := SubmoduleSystem.sub_identity_measured_systems
open Classical in
theorem lift_identity (t : Matrix ι' ι R) (S : (M.sNeMass A B hBA h).Sub ι) : lift (S.map t : (M.sNeMass A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.mvPolynomialIffEval ι' := SubmoduleSystem.matrix_identity_product_submodules t S
open Classical in
theorem lift_identity_s_ne_mass (t : Matrix ι' ι R) (S : (M.sNeMass A B hBA h).Sub ι') : lift (S.comap t : (M.sNeMass A B hBA h).Sub ι) =
    (lift S).comap (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.mvPolynomialIffEval ι := SubmoduleSystem.comap_submodule_identity_product_submodules t S
theorem lift_identity_to_submodule_system (X : M.toSubmoduleSystem.Sub (ι × κ)) : lift (finrankBound hBA h X) = X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι := SubmoduleSystem.exists_sub_injective_eq X
theorem finrank_bound_bound_finite_mass_submodule_system_lax_hom {X Y : M.toSubmoduleSystem.Sub (ι × κ)} (l : X ≤ Y) : finrankBound hBA h X ≤ finrankBound hBA h Y := SubmoduleSystem.sup_le_sup_right_inf_le_inf_right_le l
theorem rel_identity_finite_mass_submodule_system_lax_hom (S : (M.sNeMass A B hBA h).Sub ι) : FiniteMassSubmoduleSystem.rank S = (M.rel (lift S) (B.mvPolynomialIffEval ι)).toReal := by
  rw [FiniteMassSubmoduleSystem.rank, rel_identity_finite_mass_systems, lift_eq_succ]
end CompleteMeasuredSubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] (M : FiniteMassSubmoduleSystem.{u} R)
structure SubAntiAntitoneCastSuccLeSuccData where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
theorem SubAntiAntitoneCastSuccLeSuccData.submodule_system_bound (C : M.SubAntiAntitoneCastSuccLeSuccData) : (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ) ≤
    SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc := SubmoduleSystem.Sub.sub_bound_order_on_submodules fun j => C.anti j.castSucc_le_succ
def SubAntiAntitoneCastSuccLeSuccData.grImpl (C : M.SubAntiAntitoneCastSuccLeSuccData) : FiniteMassSubmoduleSystem.{u} R :=
  M.toCompleteMeasuredSubmoduleSystem.sNeMass (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc) (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ) C.submodule_system_bound
    (rel_distinct _ _)
private def SubAntiAntitoneCastSuccLeSuccData.measurableSetLeVolume (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) : M.Sub (ι × Unit × Fin C.n) :=
  MapRelIffMapInfTheory.detEqFromCols fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem SubAntiAntitoneCastSuccLeSuccData.lift_identity_finite_mass_systems (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (CompleteMeasuredSubmoduleSystem.finrankBound C.submodule_system_bound (rel_distinct _ _) (C.measurableSetLeVolume S)) = C.measurableSetLeVolume S := by
  refine MapRelIffMapInfTheory.x_identity_product_submodules ?_ ?_ <;> rw [← MapRelIffMapInfTheory.sub_identity_map_rel_iff_map_inf_theory] <;> refine MapRelIffMapInfTheory.monotone_sub_le fun j => ?_
  · exact le_sup_right
  · exact sup_le inf_le_right (SubmoduleSystem.Sub.span_bound_left (C.anti j.castSucc_le_succ))
private theorem SubAntiAntitoneCastSuccLeSuccData.rel_identity_private (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.measurableSetLeVolume S) ((SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ).mvPolynomialIffEval ι)).toReal = rank S := by
  have iteratedPreimage := fun j : Fin C.n => MapRelIffMapInfTheory.rel_eq_sub_sub_order_iso S (SubmoduleSystem.Sub.span_bound_left (ι := ι) (C.anti j.castSucc_le_succ))
  have h₁ := Fin.sum_univ_castSucc fun j => rank (S ⊓ (C.c j).pow ι)
  have h₂ := Fin.sum_univ_succ fun j => rank (S ⊓ (C.c j).pow ι)
  rw [C.last, SubmoduleSystem.Sub.sub_eq_bot_exacts, inf_bot_eq, rank_bot] at h₁
  rw [C.first, SubmoduleSystem.Sub.sub_eq_top_left, inf_top_eq] at h₂
  rw [← MapRelIffMapInfTheory.sub_identity_map_rel_iff_map_inf_theory, measurableSetLeVolume, MapRelIffMapInfTheory.rel_identity_map_rel_iff_map_inf_theory, ENNReal.toReal_sum fun _ _ => rel_distinct _ _]
  simp only [iteratedPreimage, Finset.sum_sub_distrib]
  linarith
theorem SubAntiAntitoneCastSuccLeSuccData.submodule_system_iff_finite_mass_submodule_system_lax_hom (C : M.SubAntiAntitoneCastSuccLeSuccData) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.grImpl.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ SubmoduleSystem.submoduleProductSubmodules _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ SubmoduleSystem.Sub.pow ι (C.c j.castSucc) ⊔ SubmoduleSystem.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => CompleteMeasuredSubmoduleSystem.finrankBound C.submodule_system_bound (rel_distinct _ _) (C.measurableSetLeVolume S), fun S T h => CompleteMeasuredSubmoduleSystem.finrank_bound_bound_finite_mass_submodule_system_lax_hom <|
    MapRelIffMapInfTheory.monotone_sub_le fun j => sup_le_sup_right (inf_le_inf_right _ h) _⟩, fun S => ?_, ?_, fun S x => ?_⟩
  · exact (CompleteMeasuredSubmoduleSystem.rel_identity_finite_mass_submodule_system_lax_hom _).trans ((congrArg (fun X => (M.rel X _).toReal) (C.lift_identity_finite_mass_systems S)).trans (C.rel_identity_private S))
  · refine CompleteMeasuredSubmoduleSystem.injective_gt_commute ((C.lift_identity_finite_mass_systems ⊤).trans (Eq.trans ?_ CompleteMeasuredSubmoduleSystem.lift_eq_cast_succ.symm))
    rw [← MapRelIffMapInfTheory.sub_identity_map_rel_iff_map_inf_theory]
    exact congrArg MapRelIffMapInfTheory.detEqFromCols (funext fun j => by
      rw [top_inf_eq, sup_eq_left.2 (SubmoduleSystem.Sub.span_bound_left (C.anti j.castSucc_le_succ))])
  · exact (congrArg (x ∈ ·.1) (C.lift_identity_finite_mass_systems S)).to_iff.trans MapRelIffMapInfTheory.iff_iff_sub_sub
def SubAntiAntitoneCastSuccLeSuccData.subFiniteMassSystems (C : M.SubAntiAntitoneCastSuccLeSuccData) (ι : Type) [Fintype ι] : M.Sub ι →o C.grImpl.Sub ι := (C.submodule_system_iff_finite_mass_submodule_system_lax_hom ι).choose
def SubAntiAntitoneCastSuccLeSuccData.step_condition_steps_closed (C : M.SubAntiAntitoneCastSuccLeSuccData) (x : M.F) : C.grImpl.F :=
  L2Filtration.mapRankPreserving (C.subFiniteMassSystems Unit) (C.submodule_system_iff_finite_mass_submodule_system_lax_hom Unit).choose_spec.1 (C.submodule_system_iff_finite_mass_submodule_system_lax_hom Unit).choose_spec.2.1 x
theorem SubAntiAntitoneCastSuccLeSuccData.lift_iff_submodule_system (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (CompleteMeasuredSubmoduleSystem.lift (C.subFiniteMassSystems ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ SubmoduleSystem.Sub.pow ι (C.c j.castSucc) ⊔ SubmoduleSystem.Sub.pow ι (C.c j.succ)).1 := (C.submodule_system_iff_finite_mass_submodule_system_lax_hom ι).choose_spec.2.2 S x
private theorem SubAntiAntitoneCastSuccLeSuccData.lift_identity_finite_mass_submodule_system_lax_hom (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (C.subFiniteMassSystems ι S) = C.measurableSetLeVolume S := SubmoduleSystem.Sub.ext fun x => (C.lift_iff_submodule_system S x).trans MapRelIffMapInfTheory.iff_iff_sub_sub.symm
theorem SubAntiAntitoneCastSuccLeSuccData.lift_iff_lift_identity_le (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) :
    (C.subFiniteMassSystems ι A).map t ≤ C.subFiniteMassSystems κ (A.map t) := by
  refine CompleteMeasuredSubmoduleSystem.lift_iff.1 ((CompleteMeasuredSubmoduleSystem.lift_identity t _).trans_le (sup_le ?_ (MapRelIffMapInfTheory.sub_identity_bot_le_le _)))
  rw [C.lift_identity_finite_mass_submodule_system_lax_hom, C.lift_identity_finite_mass_submodule_system_lax_hom]
  exact (MapRelIffMapInfTheory.sub_le_sub_order_iso t _).trans (MapRelIffMapInfTheory.monotone_sub_le fun j => MapRelIffMapInfTheory.sub_sup_le_sup_le t A _ _)
theorem SubAntiAntitoneCastSuccLeSuccData.comap_submodule_bound_finite_mass_submodule_system_lax_hom (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ) :
    C.subFiniteMassSystems ι (B.comap t) ≤ (C.subFiniteMassSystems κ B).comap t :=
  SubmoduleSystem.Sub.comap_submodule_iff.1 ((C.lift_iff_lift_identity_le t _).trans ((C.subFiniteMassSystems κ).mono (SubmoduleSystem.Sub.comap_submodule_le_b t B)))
theorem SubAntiAntitoneCastSuccLeSuccData.direct_sum_submodules_identity_finite_mass_submodule_system_lax_hom (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    C.subFiniteMassSystems (ι ⊕ κ) (A.directSum B) = (C.subFiniteMassSystems ι A).directSum (C.subFiniteMassSystems κ B) := by
  refine CompleteMeasuredSubmoduleSystem.injective_gt_commute (SubmoduleSystem.Sub.ext fun x => (C.lift_iff_submodule_system _ x).trans (Iff.trans ?_ MapRelIffMapInfTheory.direct_sum_submodules_iff_inl_sub_order_iso.symm))
  refine Iff.trans ?_ (and_congr (C.lift_iff_submodule_system A _) (C.lift_iff_submodule_system B _)).symm
  simp only [MapRelIffMapInfTheory.direct_sum_submodules_identity_sub_order_iso, SubmoduleSystem.Sub.direct_sum_submodules_iff_inl, forall_and]
end FiniteMassSubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
open RadialMetricAction
structure LaxHom (M N : FiniteMassSubmoduleSystem.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  rank_app : ∀ ι [Fintype ι] (A : M.Sub ι), rank (app ι A) = rank A
  app_top : ∀ ι [Fintype ι], app ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), (app ι A).map t ≤ app κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    app ι (B.comap t) ≤ (app κ B).comap t
  app_directSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    app (ι ⊕ κ) (A.directSum B) = (app ι A).directSum (app κ B)
def LaxHom.mapFiltration {M N : FiniteMassSubmoduleSystem.{u} R} (d : LaxHom M N) (x : M.F) : N.F :=
  L2Filtration.mapRankPreserving (d.app Unit) (d.rank_app Unit) (d.app_top Unit) x
structure TopComapBoundLowIdentityCastSuccLe {M N : FiniteMassSubmoduleSystem.{u} R} (d : LaxHom M N) (V : M.F) (V' : N.F) : Prop where
  top_in_proof : L2Filtration.IsOpposite (d.mapFiltration V) V'
  comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps (d.mapFiltration V) V' (d.mapFiltration x)
  low_identity : ∀ x, conePairing (d.mapFiltration x) (d.mapFiltration V) = conePairing x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop (𝓝 (dist (d.mapFiltration x) (d.mapFiltration y)))
def SubAntiAntitoneCastSuccLeSuccData.valueNonnegPolynomialLe {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) : LaxHom M C.grImpl where
  app ι _ := C.subFiniteMassSystems ι
  rank_app ι _ := (C.submodule_system_iff_finite_mass_submodule_system_lax_hom ι).choose_spec.1
  app_top ι _ := (C.submodule_system_iff_finite_mass_submodule_system_lax_hom ι).choose_spec.2.1
  map_le := C.lift_iff_lift_identity_le
  le_comap := C.comap_submodule_bound_finite_mass_submodule_system_lax_hom
  app_directSum := C.direct_sum_submodules_identity_finite_mass_submodule_system_lax_hom
theorem SubAntiAntitoneCastSuccLeSuccData.app_gt {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) (x : M.F) : C.valueNonnegPolynomialLe.mapFiltration x = C.step_condition_steps_closed x := rfl
def LaxHom.comp {M N P : FiniteMassSubmoduleSystem.{u} R} (e : LaxHom N P) (d : LaxHom M N) : LaxHom M P where
  app ι _ := (e.app ι).comp (d.app ι)
  rank_app ι _ A := (e.rank_app ι _).trans (d.rank_app ι A)
  app_top ι _ := by simp [d.app_top, e.app_top]
  map_le t A := (e.map_le t _).trans ((e.app _).mono (d.map_le t A))
  le_comap t B := ((e.app _).mono (d.le_comap t B)).trans (e.le_comap t _)
  app_directSum A B := by simp [d.app_directSum, e.app_directSum]
theorem LaxHom.sub_app_eq {M N P : FiniteMassSubmoduleSystem.{u} R} (e : LaxHom N P) (d : LaxHom M N) (x : M.F) :
    (e.comp d).mapFiltration x = e.mapFiltration (d.mapFiltration x) := rfl
def LaxHom.SubAppConditionFiniteMassSubmoduleSystemLaxHom {M N : FiniteMassSubmoduleSystem.{u} R} (d : LaxHom M N) {G : Type} [Group G] (a : ClosedAppSubAppData G M) (b : ClosedAppSubAppData G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.app ι ((a.hom g).app ι A) = (b.hom g).app ι (d.app ι A)

def relDistinctSubmoduleSystem (M : FiniteMassSubmoduleSystem.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : FiniteMassSubmoduleSystem.{u} R := M.toCompleteMeasuredSubmoduleSystem.sNeMass a b h (rel_distinct _ _)
theorem submodule_system_gt_rel {J : Type} [Fintype J] (M : J → FiniteMassSubmoduleSystem.{u} R) : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    fun A B => ∑ j, (M j).rel (SubmoduleSystem.productComponent A j) (SubmoduleSystem.productComponent B j) := MapRelIffMapInfTheory.submodule_system_gt_rel M
theorem submodule_system_gt_rel_finite_mass_submodule_system_lax_hom {J : Type} [Fintype J] (M : J → FiniteMassSubmoduleSystem.{u} R) : StrictSubRelRelMapDataMeasuredSubmoduleSystem (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    (fun A B => ∑ j, (M j).rel (SubmoduleSystem.productComponent A j) (SubmoduleSystem.productComponent B j)) (submodule_system_gt_rel M)) := MapRelIffMapInfTheory.submodule_system_gt_rel_finite_mass_submodule_system_lax_hom M _
def productSubmodules {J : Type} [Fintype J] (M : J → FiniteMassSubmoduleSystem.{u} R) : FiniteMassSubmoduleSystem.{u} R := FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    (fun A B => ∑ j, (M j).rel (SubmoduleSystem.productComponent A j) (SubmoduleSystem.productComponent B j)) (submodule_system_gt_rel M)) (submodule_system_gt_rel_finite_mass_submodule_system_lax_hom M)
def subFiniteMassSubmoduleSystemLaxHom {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.relDistinctSubmoduleSystem b a h).Sub ι where
  toFun S := CompleteMeasuredSubmoduleSystem.finrankBound h (rel_distinct _ _) (S.comap (selImpl R fun i => (i, ())))
  monotone' _ _ l := CompleteMeasuredSubmoduleSystem.finrank_bound_bound_finite_mass_submodule_system_lax_hom (SubmoduleSystem.Sub.monotone_setoid _ l)
private theorem lift_identity_private {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (subFiniteMassSubmoduleSystemLaxHom h ι S) = MapRelIffMapInfTheory.up ι (S ⊓ a.pow ι ⊔ b.pow ι) := MapRelIffMapInfTheory.order_iso_map_sup_eq h S
theorem sub_identity_finite_mass_submodule_system_lax_hom {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    rank (subFiniteMassSubmoduleSystemLaxHom h ι S) = rank (S ⊓ a.pow ι) - rank (S ⊓ b.pow ι) := by
  refine (CompleteMeasuredSubmoduleSystem.rel_identity_finite_mass_submodule_system_lax_hom _).trans ?_
  rw [lift_identity_private, ← MapRelIffMapInfTheory.pow_le_add_sub_order_iso, MapRelIffMapInfTheory.rel_identity_sub_order_iso, MapRelIffMapInfTheory.rel_eq_sub_sub_order_iso S (SubmoduleSystem.Sub.span_bound_left h)]
theorem sub_le_mul_finite_mass_submodule_system_lax_hom {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (subFiniteMassSubmoduleSystemLaxHom h Unit S) - val (subFiniteMassSubmoduleSystemLaxHom h Unit T) ≤ 1 * (val S - val T) := by
  have h₁ := RealValuedLattice.rel_bound_to_measured_submodule_system S T (a.pow Unit)
  have h₂ : rank (T ⊓ b.pow Unit) ≤ rank (S ⊓ b.pow Unit) := pow_le_pow_left_succ_le_succ_le (inf_le_inf_right _ l)
  rw [RealValuedLattice.rel, RealValuedLattice.rel, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right _ l)] at h₁
  simp only [sub_card_eq, sub_identity_finite_mass_submodule_system_lax_hom] at h₁ ⊢
  linarith
theorem top_identity_finite_mass_submodule_system_lax_hom {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    subFiniteMassSubmoduleSystemLaxHom h ι ⊤ = ⊤ := by
  refine CompleteMeasuredSubmoduleSystem.injective_gt_commute ((lift_identity_private h ⊤).trans (Eq.trans ?_ CompleteMeasuredSubmoduleSystem.lift_eq_cast_succ.symm))
  rw [top_inf_eq, sup_eq_left.2 (SubmoduleSystem.Sub.span_bound_left h), MapRelIffMapInfTheory.pow_le_add_sub_order_iso]
theorem bot_identity_finite_mass_submodule_system_lax_hom {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    subFiniteMassSubmoduleSystemLaxHom h ι ⊥ = ⊥ := by
  refine CompleteMeasuredSubmoduleSystem.injective_gt_commute ((lift_identity_private h ⊥).trans (Eq.trans ?_ CompleteMeasuredSubmoduleSystem.lift_eq_succ.symm))
  rw [bot_inf_eq, bot_sup_eq, MapRelIffMapInfTheory.pow_le_add_sub_order_iso]
def topIdentityBotIdentity {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.relDistinctSubmoduleSystem b a h).F :=
  L2Filtration.stepStepGt (subFiniteMassSubmoduleSystemLaxHom h Unit) 1 (sub_le_mul_finite_mass_submodule_system_lax_hom h) (top_identity_finite_mass_submodule_system_lax_hom h Unit) (bot_identity_finite_mass_submodule_system_lax_hom h Unit) x
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
