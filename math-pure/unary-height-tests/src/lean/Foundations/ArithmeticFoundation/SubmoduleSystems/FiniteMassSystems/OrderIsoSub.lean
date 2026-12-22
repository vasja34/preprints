-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubOrderIso

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub MapRelIffMapInfTheory
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {A B : M.toSubmoduleSystem.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def aevalEqZeroIccSub (T : (M.sNeMass A B h hfin).Sub ι) : M.toSubmoduleSystem.Sub ι := (up ι).symm (CompleteMeasuredSubmoduleSystem.lift T)

def sub_is_saturated (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] : M.toSubmoduleSystem.Sub ι →o (M.sNeMass A B h hfin).Sub ι where
  toFun S := CompleteMeasuredSubmoduleSystem.finrankBound h hfin (up ι S)
  monotone' _ _ l := CompleteMeasuredSubmoduleSystem.finrank_bound_bound_finite_mass_submodule_system_lax_hom ((up ι).monotone l)

theorem lift_identity_icc_sub (T : (M.sNeMass A B h hfin).Sub ι) : up ι (aevalEqZeroIccSub T) = CompleteMeasuredSubmoduleSystem.lift T := (up ι).apply_symm_apply _
theorem injective_sub : Function.Injective (aevalEqZeroIccSub : (M.sNeMass A B h hfin).Sub ι → M.toSubmoduleSystem.Sub ι) :=
  (up ι).symm.injective.comp CompleteMeasuredSubmoduleSystem.injective_gt_commute
theorem above_identity_icc_sub (S T : (M.sNeMass A B h hfin).Sub ι) : aevalEqZeroIccSub (S ⊓ T) = aevalEqZeroIccSub S ⊓ aevalEqZeroIccSub T :=
  (congrArg (up ι).symm (CompleteMeasuredSubmoduleSystem.infinite_place_eq_finrank S T)).trans ((up ι).symm.map_inf _ _)
theorem above_identity (S T : (M.sNeMass A B h hfin).Sub ι) : aevalEqZeroIccSub (S ⊔ T) = aevalEqZeroIccSub S ⊔ aevalEqZeroIccSub T :=
  (congrArg (up ι).symm (CompleteMeasuredSubmoduleSystem.lift_identity_congr_arg S T)).trans ((up ι).symm.map_sup _ _)
theorem sub_eq_cast_succ : aevalEqZeroIccSub (⊤ : (M.sNeMass A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (CompleteMeasuredSubmoduleSystem.lift_eq_cast_succ.trans (pow_le_add_sub_order_iso A).symm)
theorem above_eq_low : aevalEqZeroIccSub (⊥ : (M.sNeMass A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (CompleteMeasuredSubmoduleSystem.lift_eq_succ.trans (pow_le_add_sub_order_iso B).symm)
theorem sub_identity_icc_sub (t : Matrix κ ι ℚ) (S : (M.sNeMass A B h hfin).Sub ι) :
    aevalEqZeroIccSub (S.map t : (M.sNeMass A B h hfin).Sub κ) = (aevalEqZeroIccSub S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 <| (CompleteMeasuredSubmoduleSystem.lift_identity t S).trans <| by rw [OrderIso.map_sup, map_matrix_identity_sub_order_iso, pow_le_add_sub_order_iso, lift_identity_icc_sub]
theorem comap_identity_to_fun_map_add (t : Matrix κ ι ℚ) (S : (M.sNeMass A B h hfin).Sub κ) :
    aevalEqZeroIccSub (S.comap t : (M.sNeMass A B h hfin).Sub ι) = (aevalEqZeroIccSub S).comap t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 <| (CompleteMeasuredSubmoduleSystem.lift_identity_s_ne_mass t S).trans <| by rw [OrderIso.map_inf, comap_submodule_identity_sub_order_iso, pow_le_add_sub_order_iso, lift_identity_icc_sub]
theorem le_iff_le_lift_identity_le_icc_sub (T : (M.sNeMass A B h hfin).Sub ι) : B.pow ι ≤ aevalEqZeroIccSub T :=
  above_eq_low.ge.trans ((up ι).symm.monotone (CompleteMeasuredSubmoduleSystem.lift_iff.2 bot_le))
theorem le_iff_le_lift_identity_le (T : (M.sNeMass A B h hfin).Sub ι) : aevalEqZeroIccSub T ≤ A.pow ι :=
  ((up ι).symm.monotone (CompleteMeasuredSubmoduleSystem.lift_iff.2 le_top)).trans sub_eq_cast_succ.le
theorem rel_identity_order_iso_sub (S T : (M.sNeMass A B h hfin).Sub ι) : (M.sNeMass A B h hfin).rel S T = M.rel (aevalEqZeroIccSub S) (aevalEqZeroIccSub T) := by
  rw [CompleteMeasuredSubmoduleSystem.rel_identity_finite_mass_systems, ← lift_identity_icc_sub, ← lift_identity_icc_sub, rel_identity_sub_order_iso]

theorem s_identity_order_iso_sub {S : M.toSubmoduleSystem.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) : aevalEqZeroIccSub (sub_is_saturated h hfin ι S) = S :=
  (up ι).symm_apply_eq.2 <| (CompleteMeasuredSubmoduleSystem.lift_identity_to_submodule_system _).trans <| by
    rw [← pow_le_add_sub_order_iso, ← pow_le_add_sub_order_iso, ← OrderIso.map_inf, ← OrderIso.map_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem t_identity_order_iso_sub (T : (M.sNeMass A B h hfin).Sub ι) : sub_is_saturated h hfin ι (aevalEqZeroIccSub T) = T :=
  injective_sub (s_identity_order_iso_sub (le_iff_le_lift_identity_le_icc_sub T) (le_iff_le_lift_identity_le T))
theorem t_identity_finite_mass_systems {S : M.toSubmoduleSystem.Sub ι} {T : (M.sNeMass A B h hfin).Sub ι} (e : aevalEqZeroIccSub T = S) : sub_is_saturated h hfin ι S = T :=
  e ▸ t_identity_order_iso_sub T

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
