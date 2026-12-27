-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubmoduleLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace AppSubTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem RadialMetricAction
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.SubAntiAntitoneCastSuccLeSuccData)

def submoduleIdentity (Y : Fin C.n → M.Sub ι) : C.grImpl.Sub ι := CompleteMeasuredSubmoduleSystem.finrankBound C.submodule_system_bound (rel_distinct _ _) (detEqFromCols Y)

theorem lift_identity_quotient_and_graded_systems {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (submoduleIdentity C Y) = detEqFromCols Y :=
  (CompleteMeasuredSubmoduleSystem.lift_identity_to_submodule_system _).trans (by
    rw [sub_identity_transition_map, sub_identity_transition_map, inf_eq_left.2 (monotone_sub_le ha), sup_eq_left.2 (monotone_sub_le hb)])

theorem lift_identity_sub_bot (t : Matrix κ ι R) (X : C.grImpl.Sub ι) : lift C (X.map t) =
    (lift C X).map (supportLeCard _ t) ⊔ detEqFromCols fun j : Fin C.n => (C.c j.succ).pow κ :=
  (lift_identity t X).trans (congrArg _ (sub_identity_transition_map _))

theorem lift_identity_matrix (t : Matrix κ ι R) (X : C.grImpl.Sub κ) : lift C (X.comap t) =
    (lift C X).comap (supportLeCard _ t) ⊓ detEqFromCols fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (lift_identity_s_ne_mass t X).trans (congrArg _ (sub_identity_transition_map _))

abbrev evalIdentitySubBot (j : Fin C.n) : FiniteMassSubmoduleSystem.{u} R := M.relDistinctSubmoduleSystem _ _ (coeff_le_card C j)

def subSubBot (S : ∀ j, (evalIdentitySubBot C j).Sub ι) : C.grImpl.Sub ι := submoduleIdentity C fun j => aevalEqZeroIccSub (S j)

theorem lift_identity_lift (S : ∀ j, (evalIdentitySubBot C j).Sub ι) : lift C (subSubBot C S) = detEqFromCols fun j => aevalEqZeroIccSub (S j) :=
  lift_identity_quotient_and_graded_systems C (fun j => le_iff_le_lift_identity_le_icc_sub (S j)) fun j => le_iff_le_lift_identity_le (S j)

theorem hom_ext_lift_identity_eq (S T : ∀ j, (evalIdentitySubBot C j).Sub ι) : subSubBot C (S ⊓ T) = subSubBot C S ⊓ subSubBot C T :=
  hom_ext_impl (by simp only [infinite_place_eq_finrank, lift_identity_lift, Pi.inf_apply, above_identity_icc_sub, sub_gt_transition_map])

theorem hom_ext_lift_identity_eq_sub_bot (S T : ∀ j, (evalIdentitySubBot C j).Sub ι) : subSubBot C (S ⊔ T) = subSubBot C S ⊔ subSubBot C T :=
  hom_ext_impl (by simp only [lift_identity_congr_arg, lift_identity_lift, Pi.sup_apply, above_identity, le_antisymm_sup_le_gt])

theorem eval_identity_eq_top : subSubBot C (⊤ : ∀ j, (evalIdentitySubBot C j).Sub ι) = ⊤ :=
  hom_ext_impl (by simp only [lift_eq_cast_succ, lift_identity_lift, Pi.top_apply, sub_eq_cast_succ])

theorem eval_identity_eq_bot : subSubBot C (⊥ : ∀ j, (evalIdentitySubBot C j).Sub ι) = ⊥ :=
  hom_ext_impl (by simp only [lift_eq_succ, lift_identity_lift, Pi.bot_apply, above_eq_low])

theorem hom_ext_lift_identity_gt (t : Matrix κ ι R) (S : ∀ j, (evalIdentitySubBot C j).Sub ι) :
    subSubBot C (fun j => (S j).map t) = (subSubBot C S).map t :=
  hom_ext_impl (by simp only [lift_identity_sub_bot, lift_identity_lift, sub_identity_icc_sub, le_antisymm_sup_le_gt, sub_gt_filtration_heights])

theorem comap_submodule_identity_sub_bot (t : Matrix κ ι R) (S : ∀ j, (evalIdentitySubBot C j).Sub κ) :
    subSubBot C (fun j => (S j).comap t) = (subSubBot C S).comap t :=
  hom_ext_impl (by simp only [lift_identity_matrix, lift_identity_lift, comap_identity_to_fun_map_add, sub_gt_transition_map, comap_submodule_identity_transition_map])

theorem sum_identity_sub_bot (S : ∀ j, (evalIdentitySubBot C j).Sub ι) : rank (subSubBot C S) = ∑ j, rank (S j) := by
  simp only [sum_identity_submodule_lifts C (lift_identity_lift C S), sub_identity_submodule_lifts]

theorem hom_ext_lift_identity_gt_sub_bot (S : M.Sub ι) : subSubBot C (fun j => subFiniteMassSubmoduleSystemLaxHom (coeff_le_card C j) ι S) = C.subFiniteMassSystems ι S :=
  hom_ext_impl (by simp only [lift_identity_lift, symm_apply_eq_sub_eq, lift_identity_finite_mass_submodule_system_lax_hom]; rfl)

theorem app_identity_sub_bot {J : Type} {P : J → SubmoduleSystem.{u} R} {N : SubmoduleSystem.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.comap t (S j)) = (ψ κ S).comap t) :
    ∃ φ : (SubmoduleSystem.productSubmodules P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (productSubmodulesSub S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (productComponent A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (s_identity_product_submodules S)⟩
  · rw [← sup, ← product_submodules_components A, ← product_submodules_components B, ← map_sup_sub_eq]; simp only [s_identity_product_submodules]
  · dsimp only
    rw [← inf, ← product_submodules_components A, ← product_submodules_components B, ← map_inf_sub_eq]; simp only [s_identity_product_submodules]
  · dsimp only
    rw [← sub_eq_top_product_submodules, s_identity_product_submodules, top]
  · dsimp only
    rw [← sub_eq_bot_product_submodules, s_identity_product_submodules, bot]
  · change ψ _ (productComponent (A.map t)) = (ψ _ (productComponent A)).map t
    rw [← map, ← product_submodules_components A, ← sub_theore_gt]; simp only [s_identity_product_submodules]
  · change ψ _ (productComponent (A.comap t)) = (ψ _ (productComponent A)).comap t
    rw [← comap, ← product_submodules_components A, ← comap_submodule_identity_measured_systems]; simp only [s_identity_product_submodules]

theorem rank_eq_sum_components {J : Type} [Fintype J] {P : J → FiniteMassSubmoduleSystem.{u} R} (A : (FiniteMassSubmoduleSystem.productSubmodules P).Sub ι) :
    rank A = ∑ j, rank (M := P j) (productComponent A j) := by
  have bot : productComponent (N := fun j => (P j).toSubmoduleSystem) (⊥ : (FiniteMassSubmoduleSystem.productSubmodules P).Sub ι) = ⊥ :=
    (congrArg productComponent sub_eq_bot_product_submodules.symm).trans (s_identity_product_submodules _)
  refine (ENNReal.toReal_sum fun j _ => rel_distinct _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (productComponent A j) B).toReal) (congrFun bot j)

theorem sub_identity_lipschitz_with : ∃ φ : (FiniteMassSubmoduleSystem.productSubmodules fun j => M.relDistinctSubmoduleSystem _ _ (coeff_le_card C j)).toSubmoduleSystem.Hom C.grImpl.toSubmoduleSystem, SubAppCondition φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (productSubmodulesSub fun j => subFiniteMassSubmoduleSystemLaxHom (coeff_le_card C j) ι S) = C.subFiniteMassSystems ι S := by
  obtain ⟨φ, hφ⟩ := app_identity_sub_bot (P := fun j => (evalIdentitySubBot C j).toSubmoduleSystem) (N := C.grImpl.toSubmoduleSystem) (fun ι _ => subSubBot C)
    (fun _ _ => hom_ext_lift_identity_eq C) (fun _ _ => hom_ext_lift_identity_eq_sub_bot C) (fun _ _ => eval_identity_eq_top C) (fun _ _ => eval_identity_eq_bot C)
    (fun _ _ _ _ => hom_ext_lift_identity_gt C) fun _ _ _ _ => comap_submodule_identity_sub_bot C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (hom_ext_lift_identity_gt_sub_bot C S)⟩
  have e : φ.app ι A = subSubBot C (productComponent A) := (congrArg _ (product_submodules_components A).symm).trans (hφ ι _)
  exact (congrArg rank e).trans ((sum_identity_sub_bot C _).trans (rank_eq_sum_components A).symm)
end AppSubTheory

end ArithmeticProofFramework
