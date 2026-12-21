-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.IccSub
import ArithmeticFoundation.MetricUltralimits.QuotientAndGradedSystems.SubBot
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubmoduleLifts
import ArithmeticFoundation.MetricUltralimits.QuotientAndGradedSystems.IdealBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open RadialMetricAction
namespace LaxHom
variable (d : LaxHom M N)
@[simp] theorem step_eq_app (x : M.F) (a : ℝ) : (d.mapFiltration x).step a = d.app Unit (x.step a) := rfl
include d in
theorem mass_eq : N.mass = M.mass := by rw [FiniteMassSubmoduleSystem.mass, ← d.app_top, d.rank_app, FiniteMassSubmoduleSystem.mass]
theorem sub_eq_bot_lipschitz_with : d.app ι ⊥ = ⊥ := L2Filtration.bot_identity_comp_step _ (d.rank_app ι)
theorem sub_submodule_system_eq [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : d.app κ (A.map t) = (d.app ι A).map t := AppSubTheory.sub_submodule_system_eq d h' A
theorem submodule_system_identity_lipschitz_with {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.app (ι × J) (SubmoduleSystem.Sub.pi A) = SubmoduleSystem.Sub.pi fun j => d.app ι (A j) := AppSubTheory.submodule_system_identity_lipschitz_with d A
theorem lipschitz_with_in_proof_lipschitz_with : LipschitzWith 1 d.mapFiltration := L2Filtration.lipschitz_with_in_proof _ (d.rank_app Unit) (d.app_top Unit)
theorem matrix_nonpos (x y : M.F) : conePairing x y ≤ conePairing (d.mapFiltration x) (d.mapFiltration y) := (L2Filtration.matrix_identity_finite_mass_systems _ _ _ x y).1
theorem matrix_identity_eq_lipschitz_with (x : M.F) : radius (d.mapFiltration x) = radius x := (L2Filtration.matrix_identity_finite_mass_systems _ _ _ x x).2
theorem matrix_eq_lipschitz_with (x : M.F) : (d.mapFiltration x).rankMeasure = x.rankMeasure := L2Filtration.step_identity_eq _ _ _ x
theorem matrix_eq_finite_mass_systems (x : M.F) : (d.mapFiltration x).firstMoment = x.firstMoment := L2Filtration.measurable_snd_eq _ _ _ x
theorem continuous_continuous_eq_lipschitz_with (t : ℝ≥0) (x : M.F) : d.mapFiltration (t • x) = t • d.mapFiltration x := L2Filtration.lipschitz_with_mk_one_eq _ _ _ t x
theorem value_eq_zero_lipschitz_with : d.mapFiltration 0 = 0 := L2Filtration.value_eq_zero_shift_is_compl _ _ _
theorem continuous_continuous_eq {x y : M.F} (h : conePairing (d.mapFiltration x) (d.mapFiltration y) = conePairing x y) : d.mapFiltration (x ⊞₂ y) = d.mapFiltration x ⊞₂ d.mapFiltration y :=
  L2Filtration.dist_identity_eq _ _ _ x y h
theorem sup_comm_lipschitz_with {x x' : M.F} (h : L2Filtration.IsOpposite x x') (e : dist (d.mapFiltration x) (d.mapFiltration x') = dist x x') :
    L2Filtration.IsOpposite (d.mapFiltration x) (d.mapFiltration x') := h.isometry_of_dist_eq _ _ _ e
end LaxHom

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)
theorem coeff_le_card (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
theorem mul_one_a_identity_eq (S T : M.Sub ι) : rank (C.subFiniteMassSystems ι S ⊓ C.subFiniteMassSystems ι T) =
    ∑ j, rank (subFiniteMassSubmoduleSystemLaxHom (C.coeff_le_card j) ι S ⊓ subFiniteMassSubmoduleSystemLaxHom (C.coeff_le_card j) ι T) := AppSubTheory.mul_one_a_identity_eq C S T
theorem sub_identity_lipschitz_with : ∃ φ : (FiniteMassSubmoduleSystem.productSubmodules fun j => M.relDistinctSubmoduleSystem _ _ (C.coeff_le_card j)).toSubmoduleSystem.Hom C.grImpl.toSubmoduleSystem, SubAppCondition φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (SubmoduleSystem.productSubmodulesSub fun j => subFiniteMassSubmoduleSystemLaxHom (C.coeff_le_card j) ι S) = C.subFiniteMassSystems ι S :=
  AppSubTheory.sub_identity_lipschitz_with C
theorem sub_eq_app {G : Type} [Group G] (a : ClosedAppSubAppData G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : ClosedAppSubAppData G C.grImpl, C.valueNonnegPolynomialLe.SubAppConditionFiniteMassSubmoduleSystemLaxHom a b ∧
      ∀ g ι [Fintype ι] S, CompleteMeasuredSubmoduleSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteMeasuredSubmoduleSystem.lift S) :=
  AppSubTheory.sub_eq_app C a h
theorem step_condition_lipschitz_with {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hc : ∀ j, L2Filtration.PairingsCancelAt n n' (C.c j)) :
    L2Filtration.IsOpposite (C.step_condition_steps_closed n) (C.step_condition_steps_closed n') := AppSubTheory.step_condition_lipschitz_with C h hc
end SubAntiAntitoneCastSuccLeSuccData

section leIffLeIccSub
variable {b a : M.Sub Unit} (h : b ≤ a)
@[simp] theorem step_identity_lipschitz_with (x : M.F) (c : ℝ) : (topIdentityBotIdentity h x).step c = subFiniteMassSubmoduleSystemLaxHom h Unit (x.step c) := rfl
theorem surjective_in_proof_lipschitz_with : Function.Surjective (subFiniteMassSubmoduleSystemLaxHom h ι) := fun T => ⟨_, MapRelIffMapInfTheory.t_identity_icc_sub T⟩
theorem iff_sup_le_iff_and_iff_left {S T : M.Sub ι} :
    subFiniteMassSubmoduleSystemLaxHom h ι S ≤ subFiniteMassSubmoduleSystemLaxHom h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← MapRelIffMapInfTheory.valuation_le_one_icc_sub, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, sup_le_iff, and_iff_left le_sup_right]
theorem le_inf_submodule_system_eq {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    subFiniteMassSubmoduleSystemLaxHom h ι (S ⊓ T) = subFiniteMassSubmoduleSystemLaxHom h ι S ⊓ subFiniteMassSubmoduleSystemLaxHom h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (SubmoduleSystem.Sub.span_bound_left h)
  refine MapRelIffMapInfTheory.injective_sub ?_
  rw [MapRelIffMapInfTheory.above_identity_icc_sub, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
theorem injective_sub_above_identity_eq {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    subFiniteMassSubmoduleSystemLaxHom h ι (S ⊔ T) = subFiniteMassSubmoduleSystemLaxHom h ι S ⊔ subFiniteMassSubmoduleSystemLaxHom h ι T := by
  refine MapRelIffMapInfTheory.injective_sub ?_
  rw [MapRelIffMapInfTheory.above_identity, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, ← sup_sup_distrib_right,
    inf_eq_left.2 hT, sup_comm S, sup_inf_assoc_of_le _ hT, sup_comm T]
theorem sub_identity_sup_le_le (t : Matrix κ ι R) (S : M.Sub ι) : (subFiniteMassSubmoduleSystemLaxHom h ι S).map t ≤ subFiniteMassSubmoduleSystemLaxHom h κ (S.map t) := by
  rw [← MapRelIffMapInfTheory.valuation_le_one_icc_sub, MapRelIffMapInfTheory.sub_identity_icc_sub, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, MapRelIffMapInfTheory.symm_apply_eq_sub_eq]
  exact sup_le (MapRelIffMapInfTheory.sub_sup_le_sup_le t S a b) le_sup_right
theorem le_antisymm_sub_identity_eq (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    subFiniteMassSubmoduleSystemLaxHom h κ (S.map t) = (subFiniteMassSubmoduleSystemLaxHom h ι S).map t := by
  refine le_antisymm ?_ (sub_identity_sup_le_le h t S)
  rw [← MapRelIffMapInfTheory.valuation_le_one_icc_sub, MapRelIffMapInfTheory.sub_identity_icc_sub, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, MapRelIffMapInfTheory.symm_apply_eq_sub_eq, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (SubmoduleSystem.Sub.mono_identity t le_sup_left)) _
theorem have_i_bound (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    L2Filtration.jointRankMeasure (topIdentityBotIdentity h x) (topIdentityBotIdentity h y) = L2Filtration.jointRankMeasure (L2Filtration.finrankBound b a x) (L2Filtration.finrankBound b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [MapRelIffMapInfTheory.icc_sub_identity, MapRelIffMapInfTheory.icc_sub_identity]
  exact L2Filtration.matrix_matrix_identity_eq_shift_is_compl _ _ _ (MapRelIffMapInfTheory.iccSub h).map_inf _ _
theorem lipschitz_with_in_proof_finite_mass_systems : LipschitzWith 1 (topIdentityBotIdentity h) :=
  .mk_one fun x y => (L2Filtration.dist_bound_shift_is_compl (subFiniteMassSubmoduleSystemLaxHom h Unit) 1 _ _ _ x y).trans_eq (by simp)
end leIffLeIccSub
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
