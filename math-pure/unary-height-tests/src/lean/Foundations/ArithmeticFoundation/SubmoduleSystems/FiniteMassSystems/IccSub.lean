-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubSubmoduleSystem
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MapRelIffMapInfTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section leIffLeIccSub
variable {b a : M.Sub Unit} {h : b ≤ a}

def aevalEqZeroIccSub (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : M.Sub ι := (up ι).symm (CompleteMeasuredSubmoduleSystem.lift T)

theorem lift_identity_icc_sub (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : up ι (aevalEqZeroIccSub T) = CompleteMeasuredSubmoduleSystem.lift T := (up ι).apply_symm_apply _
theorem valuation_le_one_icc_sub {S T : (M.relDistinctSubmoduleSystem b a h).Sub ι} : aevalEqZeroIccSub S ≤ aevalEqZeroIccSub T ↔ S ≤ T := (up ι).symm.le_iff_le.trans CompleteMeasuredSubmoduleSystem.lift_iff
theorem injective_sub : Function.Injective (aevalEqZeroIccSub : (M.relDistinctSubmoduleSystem b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (valuation_le_one_icc_sub.1 e.le) (valuation_le_one_icc_sub.1 e.ge)
theorem symm_apply_eq_sub_eq (S : M.Sub ι) : aevalEqZeroIccSub (subFiniteMassSubmoduleSystemLaxHom h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (up ι).symm_apply_eq.2 (order_iso_map_sup_eq h S)
theorem above_identity_icc_sub (S T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZeroIccSub (S ⊓ T) = aevalEqZeroIccSub S ⊓ aevalEqZeroIccSub T :=
  (congrArg (up ι).symm (CompleteMeasuredSubmoduleSystem.infinite_place_eq_finrank S T)).trans ((up ι).symm.map_inf _ _)
theorem above_identity (S T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZeroIccSub (S ⊔ T) = aevalEqZeroIccSub S ⊔ aevalEqZeroIccSub T :=
  (congrArg (up ι).symm (CompleteMeasuredSubmoduleSystem.lift_identity_congr_arg S T)).trans ((up ι).symm.map_sup _ _)
theorem sub_identity_icc_sub (t : Matrix κ ι R) (S : (M.relDistinctSubmoduleSystem b a h).Sub ι) :
    aevalEqZeroIccSub (S.map t : (M.relDistinctSubmoduleSystem b a h).Sub κ) = (aevalEqZeroIccSub S).map t ⊔ b.pow κ :=
  (up κ).symm_apply_eq.2 <| (CompleteMeasuredSubmoduleSystem.lift_identity t S).trans <| by rw [OrderIso.map_sup, map_matrix_identity_sub_order_iso, pow_le_add_sub_order_iso, lift_identity_icc_sub]
theorem maximal_ideal_iff_icc_sub {T : (M.relDistinctSubmoduleSystem b a h).Sub ι} {x} : x ∈ (aevalEqZeroIccSub T).1 ↔ (fun p => x p.1) ∈ (CompleteMeasuredSubmoduleSystem.lift T).1 :=
  iff_sub_sub_order_iso
theorem le_iff_le_lift_identity_le_icc_sub (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : b.pow ι ≤ aevalEqZeroIccSub T :=
  (up ι).le_iff_le.1 (by rw [pow_le_add_sub_order_iso, lift_identity_icc_sub]; exact sub_identity_bot_le_le T)
theorem le_iff_le_lift_identity_le (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZeroIccSub T ≤ a.pow ι :=
  (up ι).le_iff_le.1 (by rw [pow_le_add_sub_order_iso, lift_identity_icc_sub]; exact le_top_sub_identity_le T)
theorem s_identity_icc_sub {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) : aevalEqZeroIccSub (subFiniteMassSubmoduleSystemLaxHom h ι S) = S := by
  rw [symm_apply_eq_sub_eq, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem t_identity_icc_sub (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : subFiniteMassSubmoduleSystemLaxHom h ι (aevalEqZeroIccSub T) = T :=
  injective_sub (s_identity_icc_sub (le_iff_le_lift_identity_le_icc_sub T) (le_iff_le_lift_identity_le T))

theorem s_identity_eq_icc_sub (c : Set.Icc b a) : aevalEqZeroIccSub (subFiniteMassSubmoduleSystemLaxHom h Unit c.1) = c.1 :=
  s_identity_icc_sub ((n_identity b).le.trans c.2.1) (c.2.2.trans (n_identity a).ge)

theorem iff_subtype_coe_le_coe {c d : Set.Icc b a} : subFiniteMassSubmoduleSystemLaxHom h Unit c.1 ≤ subFiniteMassSubmoduleSystemLaxHom h Unit d.1 ↔ c ≤ d := by
  rw [← valuation_le_one_icc_sub, s_identity_eq_icc_sub, s_identity_eq_icc_sub, Subtype.coe_le_coe]

def iccSub (h : b ≤ a) : Set.Icc b a ≃o (M.relDistinctSubmoduleSystem b a h).Sub Unit where
  toFun c := subFiniteMassSubmoduleSystemLaxHom h Unit c.1
  invFun T := ⟨aevalEqZeroIccSub T, (n_identity b).ge.trans (le_iff_le_lift_identity_le_icc_sub T), (le_iff_le_lift_identity_le T).trans (n_identity a).le⟩
  left_inv c := Subtype.ext (s_identity_eq_icc_sub c)
  right_inv := t_identity_icc_sub
  map_rel_iff' := iff_subtype_coe_le_coe

theorem icc_sub_identity_icc_sub [Fact (b ≤ a)] (c : Set.Icc b a) : val (iccSub h c) = val c := by
  refine (sub_identity_finite_mass_submodule_system_lax_hom h c.1).trans ?_
  rw [n_identity, n_identity, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1]
  rfl

theorem icc_sub_identity_finite_mass_systems [Fact (b ≤ a)] (S : M.Sub Unit) : iccSub h (L2Filtration.isLocalRingResidueField b a S) = subFiniteMassSubmoduleSystemLaxHom h Unit S := by
  refine injective_sub ((symm_apply_eq_sub_eq (S ⊓ a ⊔ b)).trans ?_)
  rw [symm_apply_eq_sub_eq, n_identity, n_identity, inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem icc_sub_identity [Fact (b ≤ a)] (x : M.F) : topIdentityBotIdentity h x =
    L2Filtration.mapRankPreserving ⟨iccSub h, (iccSub h).monotone⟩ icc_sub_identity_icc_sub (iccSub h).map_top (L2Filtration.finrankBound b a x) :=
  L2Filtration.ext (funext fun c => (icc_sub_identity_finite_mass_systems (x.step c)).symm)
end leIffLeIccSub

end ArithmeticProofFramework.MapRelIffMapInfTheory
