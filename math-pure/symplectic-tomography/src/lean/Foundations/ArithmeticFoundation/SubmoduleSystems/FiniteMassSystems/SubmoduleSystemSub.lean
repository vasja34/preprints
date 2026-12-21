-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.LipschitzWith
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.MvPolynomialIffHyperfilter
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.IdealInclusionIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteMassSubmoduleSystem.{u} R} {N N' : FiniteMassSubmoduleSystem.{u} R}
  (U : UltrafilterSubmoduleSystemProduct 𝒰 M N)
open RadialMetricAction
abbrev mvPolynomialIffHyperfilter (x : ∀ i, (M i).F) : N.F := (U.subAppUltrafilter Unit).mvPolynomialIffHyperfilter x
theorem to_ring_hom_eq_algebra_map (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem)
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) : ∃ Φ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem, SubAppCondition Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := SubmoduleSystem.Hom.app_identity_submodule_system φ
  have hAppEqIdealInclusion : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (SubmoduleSystem.productSubmodulesSub S) = U'.idealInclusion fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.size_bound (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := SubmoduleSystem.bijective_sub.2 A
    obtain ⟨T, rfl⟩ := SubmoduleSystem.bijective_sub.2 B
    rw [hAppEqIdealInclusion, hAppEqIdealInclusion, UltrafilterLeNhdsLimTheory.ideal_inclusion_identity_finite_mass_systems U U' h e]
  have subringIdealInclusion : ∀ ι [Fintype ι] S, Φ.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (hAppEqIdealInclusion ι S)
  refine ⟨Φ, fun ι _ A => ?_, subringIdealInclusion⟩
  obtain ⟨S, rfl⟩ := U.surjective_comap A
  rw [subringIdealInclusion, U'.ideal_inclusion_identity_subring_ideal_inclusion, U.ideal_inclusion_identity_subring_ideal_inclusion]
  exact tendsto_gt_identity (h.mono fun i hi => hi ι (S i))
theorem sub_eq_app {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, ClosedAppSubAppData (G i) (M i)) : ∃ b : ClosedAppSubAppData (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ comapBound hΦ using fun g : ∀ i, G i =>
    U.to_ring_hom_eq_algebra_map U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).cone_step (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, comapBound⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.surjective_comap A
  · simp only [hΦ, Pi.one_apply, SubmoduleSystem.Action.one]
  · simp only [hΦ, Pi.mul_apply, SubmoduleSystem.Action.mul]
theorem app_eq_ideal_inclusion {G : Type} [Group G] (a : ∀ i, ClosedAppSubAppData G (M i)) : ∃ b : ClosedAppSubAppData G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.sub_eq_app a
  ⟨b.comapSubmodule (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem cls_identity_submodule_system_sub (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (d : ∀ i, LaxHom (M i) (M' i)) : ∃ D : LaxHom N N',
    ∀ ι [Fintype ι] S, D.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (d i).app ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.idealInclusion S) = U'.idealInclusion fun i => (d i).app ι (S i) :=
    fun ι _ => ((U.subAppUltrafilter ι).injective_eq_is_pushout (U'.subAppUltrafilter ι) (fun i => (d i).app ι) 1 (.of_forall fun i =>
      ⟨((d i).app ι).mono, fun a b _ => by simp only [sub_card_eq, LaxHom.rank_app, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.surjective_comap A
    simp only [hF, ideal_inclusion_identity_subring_ideal_inclusion, LaxHom.rank_app]
  · rw [← U.ideal_inclusion_eq_top, hF, ← U'.ideal_inclusion_eq_top]
    exact congrArg _ (funext fun i => (d i).app_top ι)
  · obtain ⟨S, rfl⟩ := U.surjective_comap A
    rw [← ideal_inclusion_identity_matrix, hF, hF, ← ideal_inclusion_identity_matrix]
    exact U'.monotone_ideal_inclusion fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.surjective_comap A
    rw [← ideal_inclusion_identity_submodule_system, hF, hF, ← ideal_inclusion_identity_submodule_system]
    exact U'.monotone_ideal_inclusion fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.surjective_comap A
    obtain ⟨T, rfl⟩ := U.surjective_comap B
    simp only [← ideal_inclusion_identity_app_ultrafilter, hF, LaxHom.app_directSum]
theorem ideal_inclusion_identity_submodule_system_sub {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    rank (U.idealInclusion fun i => (d i).app ι A) = rank A := by simp only [U.ideal_inclusion_identity_subring_ideal_inclusion, LaxHom.rank_app, tendsto_gt_eq_c]
def valueNonnegPolynomialLe {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) : LaxHom M₀ N where
  app ι _ := ⟨fun A => U.idealInclusion fun i => (d i).app ι A, fun _ _ h => U.monotone_ideal_inclusion fun i => ((d i).app ι).mono h⟩
  rank_app := U.ideal_inclusion_identity_submodule_system_sub d
  app_top ι _ := (congrArg U.idealInclusion (funext fun i => (d i).app_top ι)).trans U.ideal_inclusion_eq_top
  map_le t A := (U.ideal_inclusion_identity_matrix t _).ge.trans (U.monotone_ideal_inclusion fun i => (d i).map_le t A)
  le_comap t B := (U.monotone_ideal_inclusion fun i => (d i).le_comap t B).trans (U.ideal_inclusion_identity_submodule_system t _).le
  app_directSum A B := (congrArg U.idealInclusion (funext fun i => (d i).app_directSum A B)).trans (U.ideal_inclusion_identity_app_ultrafilter _ _)
theorem ideal_inclusion_identity_finite_mass_submodule_system {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.valueNonnegPolynomialLe d).app ι A = U.idealInclusion fun i => (d i).app ι A := rfl
theorem of_forall_gt {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (x : M₀.F) : L2Filtration.FilterDistCondition 𝒰 fun i => (d i).mapFiltration x :=
  .box_lim_identity (.of_forall fun i => (d i).matrix_eq_lipschitz_with x)
theorem app_gt {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (x : M₀.F) :
    (U.valueNonnegPolynomialLe d).mapFiltration x = U.mvPolynomialIffHyperfilter fun i => (d i).mapFiltration x :=
  (U.subAppUltrafilter Unit).lim_filter_gt (fun i => (d i).app Unit) _ _ _ _ _ (fun _ => rfl) x
theorem ideal_inclusion_submodule_system {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) {G : Type} [Group G] {a₀ : ClosedAppSubAppData G M₀}
    {a : ∀ i, ClosedAppSubAppData G (M i)} (h : ∀ i, (d i).SubAppConditionFiniteMassSubmoduleSystemLaxHom a₀ (a i)) {b : ClosedAppSubAppData G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((a i).hom g).app ι (S i)) :
    (U.valueNonnegPolynomialLe d).SubAppConditionFiniteMassSubmoduleSystemLaxHom a₀ b := fun g ι _ A => by
  rw [ideal_inclusion_identity_finite_mass_submodule_system, ideal_inclusion_identity_finite_mass_submodule_system, hb]; exact congrArg U.idealInclusion (funext fun i => h i g ι A)
def submoduleSystemSubFiniteMassSystems {M₀ : FiniteMassSubmoduleSystem.{u} R} (φ : ∀ i, M₀.toSubmoduleSystem.Hom (M i).toSubmoduleSystem) : M₀.toSubmoduleSystem.Hom N.toSubmoduleSystem := U.hom.comp (SubmoduleSystem.Hom.productHom φ)
theorem app_eq_ideal_inclusion_submodule_system_sub {M₀ : FiniteMassSubmoduleSystem.{u} R} (φ : ∀ i, M₀.toSubmoduleSystem.Hom (M i).toSubmoduleSystem) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.submoduleSystemSubFiniteMassSystems φ).app ι A = U.idealInclusion fun i => (φ i).app ι A := rfl
theorem mono_ideal_inclusion {M₀ : FiniteMassSubmoduleSystem.{u} R} {φ : ∀ i, M₀.toSubmoduleSystem.Hom (M i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) : SubAppCondition (U.submoduleSystemSubFiniteMassSystems φ) := fun ι _ A => by
  rw [app_eq_ideal_inclusion_submodule_system_sub, ideal_inclusion_identity_subring_ideal_inclusion, tendsto_gt_identity (g := fun _ => rank A) (h.mono fun _ e => e ι A), tendsto_gt_eq_c]
theorem lim_identity_submodule_system_sub (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (d : ∀ i, LaxHom (M i) (M' i)) {D : LaxHom N N'}
    (hD : ∀ ι [Fintype ι] S, D.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (d i).app ι (S i)) {x : ∀ i, (M i).F}
    (hx : L2Filtration.FilterDistCondition 𝒰 x) : D.mapFiltration (U.mvPolynomialIffHyperfilter x) = U'.mvPolynomialIffHyperfilter fun i => (d i).mapFiltration (x i) :=
  (U.subAppUltrafilter Unit).cls_gt (U'.subAppUltrafilter Unit) (fun i => (d i).app Unit) _ _ _ _ _ (hD Unit) hx
theorem src_eq_lim {G : Type} [Group G] {b : ClosedAppSubAppData G N} {g : G} {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M i).toSubmoduleSystem}
    (h : ∀ i, SubAppCondition (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.idealInclusion S) = U.idealInclusion fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : L2Filtration.FilterDistCondition 𝒰 x) : b.linearMapIff g (U.mvPolynomialIffHyperfilter x) = U.mvPolynomialIffHyperfilter fun i => mapFiltration (φ i) (h i Unit) (x i) :=
  (U.subAppUltrafilter Unit).cls_gt (U.subAppUltrafilter Unit) _ (fun i => h i Unit) (fun i => (φ i).app_eq_top) _ (b.logLeNatAbs g Unit)
    (b.hom g).app_eq_top hb hx
end FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct

end ArithmeticProofFramework
