-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.TransitionMap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace AppSubTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section LaxHom
variable (d : LaxHom M N)
theorem sub_submodule_system_eq [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
    d.app κ (A.map t) = (d.app ι A).map t := by
  refine (eq_of_le_of_rank_ge (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.rank_app, sub_inf_bot_eq (comap_submodule_eq_bot h), sub_inf_bot_eq (comap_submodule_eq_bot h), d.rank_app]

theorem submodule_system_identity_lipschitz_with {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.app (ι × J) (Sub.pi A) = Sub.pi fun j => d.app ι (A j) := by
  refine eq_of_le_of_rank_ge (fun x hx => Sub.submodule_system_iff.2 fun j => ?_) (le_of_eq ?_)
  · have le : Sub.pi A ≤ (A j).comap (selImpl R fun i => (i, j)) := fun y hy => comap_submodule_iff_order_on_submodules.2 (Sub.submodule_system_iff.1 hy j)
    exact comap_submodule_iff_order_on_submodules.1 (d.le_comap _ _ ((d.app _).mono le hx))
  · simp only [d.rank_app, submodule_system_eq_sum]

end LaxHom

section leIffLeIccSub
variable {b a : M.Sub Unit} {h : b ≤ a}
def aevalEqZeroIccSub (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : M.Sub ι := transitionMapImpl (CompleteMeasuredSubmoduleSystem.lift X)

theorem above_identity_icc_sub (X Y : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZeroIccSub (X ⊓ Y) = aevalEqZeroIccSub X ⊓ aevalEqZeroIccSub Y :=
  (congrArg transitionMapImpl (CompleteMeasuredSubmoduleSystem.infinite_place_eq_finrank X Y)).trans (transition_map_identity_dep_subalgebra_end_degree_dep_data _ _)

theorem above_identity (X Y : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZeroIccSub (X ⊔ Y) = aevalEqZeroIccSub X ⊔ aevalEqZeroIccSub Y :=
  (congrArg transitionMapImpl (CompleteMeasuredSubmoduleSystem.lift_identity_congr_arg X Y)).trans (transition_map_identity_step_rank_integrals _ _)

theorem sub_eq_cast_succ : aevalEqZeroIccSub (⊤ : (M.relDistinctSubmoduleSystem b a h).Sub ι) = a.pow ι := (congrArg transitionMapImpl CompleteMeasuredSubmoduleSystem.lift_eq_cast_succ).trans (transition_map_identity_transition_map a)

theorem above_eq_low : aevalEqZeroIccSub (⊥ : (M.relDistinctSubmoduleSystem b a h).Sub ι) = b.pow ι := (congrArg transitionMapImpl CompleteMeasuredSubmoduleSystem.lift_eq_succ).trans (transition_map_identity_transition_map b)

theorem sub_identity_icc_sub (t : Matrix κ ι R) (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) :
    aevalEqZeroIccSub (X.map t : (M.relDistinctSubmoduleSystem b a h).Sub κ) = (aevalEqZeroIccSub X).map t ⊔ b.pow κ :=
  (congrArg transitionMapImpl (lift_identity t X)).trans (by rw [transition_map_identity_step_rank_integrals, transition_map_identity, transition_map_identity_transition_map, aevalEqZeroIccSub])

theorem comap_identity_to_fun_map_add (t : Matrix κ ι R) (X : (M.relDistinctSubmoduleSystem b a h).Sub κ) :
    aevalEqZeroIccSub (X.comap t : (M.relDistinctSubmoduleSystem b a h).Sub ι) = (aevalEqZeroIccSub X).comap t ⊓ a.pow ι :=
  (congrArg transitionMapImpl (lift_identity_s_ne_mass t X)).trans (by rw [transition_map_identity_dep_subalgebra_end_degree_dep_data, transition_map_identity_private, transition_map_identity_transition_map, aevalEqZeroIccSub])

theorem le_iff_le_lift_identity_le_icc_sub (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : b.pow ι ≤ aevalEqZeroIccSub X :=
  (transition_map_identity_transition_map b).symm.trans_le (transition_map_bound (lift_bound_filtration_heights X))

theorem le_iff_le_lift_identity_le (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZeroIccSub X ≤ a.pow ι :=
  (transition_map_bound (lift_bound_transition_map X)).trans_eq (transition_map_identity_transition_map a)

theorem sub_identity_submodule_lifts (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : rank X = rank (aevalEqZeroIccSub X) - rank (M := M) (b.pow ι) := by
  rw [aevalEqZeroIccSub, tendsto_bound_transition_map, ← transition_map_identity_transition_map, tendsto_bound_transition_map]
  exact lift_rel_identity_eq X

theorem symm_apply_eq_sub_eq (S : M.Sub ι) : aevalEqZeroIccSub (subFiniteMassSubmoduleSystemLaxHom h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg transitionMapImpl (CompleteMeasuredSubmoduleSystem.lift_identity_to_submodule_system _)).trans (by rw [transition_map_identity_step_rank_integrals, transition_map_identity_dep_subalgebra_end_degree_dep_data, transition_map_eq_s, transition_map_identity_transition_map, transition_map_identity_transition_map])
end leIffLeIccSub

variable (C : M.SubAntiAntitoneCastSuccLeSuccData)
theorem coeff_le_card (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ

def iteratedPreimage (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.grImpl.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CompleteMeasuredSubmoduleSystem.lift X

variable {C} in
theorem lift_iff {X Y : C.grImpl.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := CompleteMeasuredSubmoduleSystem.lift_iff

variable {C} in
theorem hom_ext_impl {X Y : C.grImpl.Sub ι} (h : lift C X = lift C Y) : X = Y := CompleteMeasuredSubmoduleSystem.injective_gt_commute h

theorem infinite_place_eq_finrank (X Y : C.grImpl.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := CompleteMeasuredSubmoduleSystem.infinite_place_eq_finrank X Y

theorem lift_identity_congr_arg (X Y : C.grImpl.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := CompleteMeasuredSubmoduleSystem.lift_identity_congr_arg X Y

theorem lift_eq_cast_succ : lift C (⊤ : C.grImpl.Sub ι) = detEqFromCols fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  CompleteMeasuredSubmoduleSystem.lift_eq_cast_succ.trans (sub_identity_transition_map _)

theorem lift_eq_succ : lift C (⊥ : C.grImpl.Sub ι) = detEqFromCols fun j : Fin C.n => (C.c j.succ).pow ι :=
  CompleteMeasuredSubmoduleSystem.lift_eq_succ.trans (sub_identity_transition_map _)

theorem lift_identity_finite_mass_submodule_system_lax_hom (S : M.Sub ι) : lift C (C.subFiniteMassSystems ι S) = detEqFromCols (iteratedPreimage C S) :=
  a_eq_b fun x => (C.lift_iff_submodule_system S x).trans iff_iff_sub_sub.symm

theorem sum_identity_submodule_lifts {X : C.grImpl.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = detEqFromCols Y) :
    rank X = ∑ j, (rank (Y j) - rank (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← equiv_refl_transition_map, ← equiv_refl_transition_map, ← h, ← sub_identity_transition_map]
  exact lift_rel_identity_eq X

theorem iterated_preimage_identity_submodule_lifts (S T : M.Sub ι) : rank (C.subFiniteMassSystems ι S ⊓ C.subFiniteMassSystems ι T) =
    ∑ j, (rank (iteratedPreimage C S j ⊓ iteratedPreimage C T j) - rank (M := M) ((C.c j.succ).pow ι)) :=
  sum_identity_submodule_lifts C (by rw [infinite_place_eq_finrank, lift_identity_finite_mass_submodule_system_lax_hom, lift_identity_finite_mass_submodule_system_lax_hom, sub_gt_transition_map])

theorem mul_one_a_identity_eq (S T : M.Sub ι) : rank (C.subFiniteMassSystems ι S ⊓ C.subFiniteMassSystems ι T) =
    ∑ j, rank (subFiniteMassSubmoduleSystemLaxHom (coeff_le_card C j) ι S ⊓ subFiniteMassSubmoduleSystemLaxHom (coeff_le_card C j) ι T) := by
  rw [iterated_preimage_identity_submodule_lifts]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_identity_submodule_lifts, above_identity_icc_sub, symm_apply_eq_sub_eq, symm_apply_eq_sub_eq, iteratedPreimage, iteratedPreimage]

theorem sub_eq_app {G : Type} [Group G] (a : FiniteMassSubmoduleSystem.ClosedAppSubAppData G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : FiniteMassSubmoduleSystem.ClosedAppSubAppData G C.grImpl, C.valueNonnegPolynomialLe.SubAppConditionFiniteMassSubmoduleSystemLaxHom a b ∧
      ∀ g ι [Fintype ι] S, CompleteMeasuredSubmoduleSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteMeasuredSubmoduleSystem.lift S) := by
  obtain ⟨b, hb⟩ := a.toAction.tag_eq_mul C.submodule_system_bound (fun g => by simp only [Hom.app_eq_sub, h])
    (fun g => by simp only [Hom.app_eq_sub, h])
  refine ⟨⟨b, fun g => cone_sub fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.cone_step g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine hom_ext_impl ((lift_identity_finite_mass_submodule_system_lax_hom C _).trans (Eq.trans ?_ (hb g ι (C.subFiniteMassSystems ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.subFiniteMassSystems ι S))
  rw [lift_identity_finite_mass_submodule_system_lax_hom, app_identity_transition_map]
  simp only [iteratedPreimage, Hom.app_sup, Hom.app_identity, Hom.app_identity_measured_systems, h]
  rfl

theorem bot_le_submodule_lifts (S : M.Sub ι) : rank (C.subFiniteMassSystems ι S) = rank S := C.valueNonnegPolynomialLe.rank_app ι S

theorem is_compl_in_proof_submodule_lifts {X Y : M.Sub Unit} (h : IsCompl X Y) (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.subFiniteMassSystems Unit X) (C.subFiniteMassSystems Unit Y) := by
  have sup : C.subFiniteMassSystems Unit X ⊔ C.subFiniteMassSystems Unit Y = ⊤ := by
    refine top_unique (lift_iff.1 ?_)
    rw [lift_eq_cast_succ, lift_identity_congr_arg, lift_identity_finite_mass_submodule_system_lax_hom, lift_identity_finite_mass_submodule_system_lax_hom, ← le_antisymm_sup_le_gt]
    refine monotone_sub_le fun j => ?_
    simp only [iteratedPreimage, n_identity]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (CompleteRankLattice.a_eq_bot ?_), codisjoint_iff.2 sup⟩
  have h₁ := rank_sup_add_rank_inf (C.subFiniteMassSystems Unit X) (C.subFiniteMassSystems Unit Y)
  have h₂ := rank_sup_add_rank_inf X Y
  have h₃ : rank (⊤ : C.grImpl.Sub Unit) = rank (⊤ : M.Sub Unit) :=
    (congrArg rank (C.valueNonnegPolynomialLe.app_top _)).symm.trans (bot_le_submodule_lifts C ⊤)
  rw [sup, bot_le_submodule_lifts, bot_le_submodule_lifts] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, FiniteMassSubmoduleSystem.rank_bot] at h₂
  rw [sub_card_eq]
  linarith

theorem step_condition_lipschitz_with {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hc : ∀ j, L2Filtration.PairingsCancelAt n n' (C.c j)) :
    L2Filtration.IsOpposite (C.step_condition_steps_closed n) (C.step_condition_steps_closed n') := by
  have atoms : {a : ℝ | 0 < n.rankMeasure {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.rankMeasure) measurable_id
  refine L2Filtration.matrix_in_proof_shift_is_compl (atoms.dense_compl ℝ) fun a ha => ?_
  have ha : n.rankMeasure {a} = 0 := by simpa using ha
  exact is_compl_in_proof_submodule_lifts C (h.is_compl_linear_map ha) fun j => (h.s_eq_step_shift_is_compl _).1 (hc j) a ha
end AppSubTheory

end ArithmeticProofFramework
