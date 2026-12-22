-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.LipschitzWith

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem u_identity_univ_top_identity (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => aeval_mem_submodule_fix_sub.trans ⟨fun h => h (), fun h _ => h⟩

def detEqFromCols (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.pi T).comap (selImpl R fun p : ι × J => (p.1, (), p.2))

theorem iff_iff_sub_sub {T : J → M.Sub ι} {x} : x ∈ (detEqFromCols T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  comap_submodule_iff_order_on_submodules.trans submodule_system_iff

theorem sub_gt_transition_map (S T : J → M.Sub ι) : detEqFromCols S ⊓ detEqFromCols T = detEqFromCols fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [sub_matrix_eq, Submodule.mem_inf, iff_iff_sub_sub, forall_and]

theorem monotone_sub_le {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : detEqFromCols S ≤ detEqFromCols T := monotone_setoid _ (sub_bound_order_on_submodules h)

theorem le_antisymm_sup_le_gt (S T : J → M.Sub ι) : detEqFromCols S ⊔ detEqFromCols T = detEqFromCols fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (monotone_sub_le fun _ => le_sup_left) (monotone_sub_le fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (iff_iff_sub_sub.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, iff_iff_sub_sub.2 ha, fun p => b p.2.2 p.1, iff_iff_sub_sub.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem sub_identity_transition_map (U : J → M.Sub Unit) : (Sub.pi U).mvPolynomialIffEval ι = detEqFromCols fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [sub_iff_comap_submodule_eq_direct_sum, submodule_system_iff, iff_iff_sub_sub, aeval_mem_submodule_fix_sub]
    exact forall_comm

theorem _root_.ArithmeticProofFramework.SubmoduleSystem.Hom.app_identity_transition_map {N : SubmoduleSystem.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (detEqFromCols T) = detEqFromCols fun j => φ.app ι (T j) := by
  rw [detEqFromCols, φ.app_comap, φ.app_eq_sub, detEqFromCols]
end SubmoduleSystem.Sub

namespace CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] {M : CompleteMeasuredSubmoduleSystem.{u} R} {κ : Type} [Fintype κ] {A B : M.toSubmoduleSystem.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem lift_iff_univ_top_identity (U : (M.sNeMass A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.sNeMass A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, SubmoduleSystem.Sub.aeval_mem_submodule_fix_sub.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), SubmoduleSystem.Sub.aeval_mem_submodule_fix_sub.2 fun i => (hx i).2⟩⟩
end CompleteMeasuredSubmoduleSystem

namespace FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι]
open SubmoduleSystem.Sub RadialMetricAction

def aevalEqZeroIccSub (S : C.grImpl.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CompleteMeasuredSubmoduleSystem.lift S
theorem valuation_le_one_icc_sub {S T : C.grImpl.Sub ι} : C.aevalEqZeroIccSub S ≤ C.aevalEqZeroIccSub T ↔ S ≤ T := CompleteMeasuredSubmoduleSystem.lift_iff
theorem injective_sub : Function.Injective (C.aevalEqZeroIccSub (ι := ι)) := CompleteMeasuredSubmoduleSystem.injective_gt_commute
theorem above_identity_icc_sub (S T : C.grImpl.Sub ι) : C.aevalEqZeroIccSub (S ⊓ T) = C.aevalEqZeroIccSub S ⊓ C.aevalEqZeroIccSub T := CompleteMeasuredSubmoduleSystem.infinite_place_eq_finrank S T
theorem above_identity (S T : C.grImpl.Sub ι) : C.aevalEqZeroIccSub (S ⊔ T) = C.aevalEqZeroIccSub S ⊔ C.aevalEqZeroIccSub T := CompleteMeasuredSubmoduleSystem.lift_identity_congr_arg S T

theorem cast_succ_identity_univ_top_identity (S : M.Sub ι) :
    C.aevalEqZeroIccSub (C.subFiniteMassSystems ι S) = detEqFromCols fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  SubmoduleSystem.Sub.ext fun x => (C.lift_iff_submodule_system S x).trans iff_iff_sub_sub.symm

theorem succ_le_cast_succ_univ_top_identity (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := span_bound_left (C.coeff_le_card j)

theorem injective_sub_above_identity_eq_univ_top_identity {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.subFiniteMassSystems ι (S ⊓ T) = C.subFiniteMassSystems ι S ⊓ C.subFiniteMassSystems ι T := by
  refine C.injective_sub ?_
  rw [above_identity_icc_sub, cast_succ_identity_univ_top_identity, cast_succ_identity_univ_top_identity, cast_succ_identity_univ_top_identity, sub_gt_transition_map]
  refine congrArg detEqFromCols (funext fun j => ?_)
  have l := C.succ_le_cast_succ_univ_top_identity (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem measure_identity_univ_top_identity (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    L2Filtration.jointRankMeasure (C.step_condition_steps_closed x) (C.step_condition_steps_closed y) = L2Filtration.jointRankMeasure x y :=
  L2Filtration.measure_identity _ _ fun a b => by
    rw [L2Filtration.joint_rank_measure_ici_prod_ici]
    exact (C.valueNonnegPolynomialLe.rank_app Unit _).symm.trans
      (congrArg rank (C.injective_sub_above_identity_eq_univ_top_identity fun j => by rw [u_identity_univ_top_identity]; exact h j b))

theorem matrix_identity_univ_top_identity (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    conePairing (C.step_condition_steps_closed x) (C.step_condition_steps_closed y) = conePairing x y := by rw [L2Filtration.low_identity, L2Filtration.low_identity, C.measure_identity_univ_top_identity x h]

open Classical in
def subUnivTopIdentity (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem succ_bound (p) (j : Fin C.n) : C.c j.succ ≤ C.subUnivTopIdentity p j := by
  rw [subUnivTopIdentity]; split_ifs; exacts [C.coeff_le_card j, le_rfl]
theorem cast_succ_bound_univ_top_identity (p) (j : Fin C.n) : C.subUnivTopIdentity p j ≤ C.c j.castSucc := by
  rw [subUnivTopIdentity]; split_ifs; exacts [le_rfl, C.coeff_le_card j]
theorem cast_succ_identity_finite_mass_systems {p} {j : Fin C.n} (h : p j) : C.subUnivTopIdentity p j = C.c j.castSucc := ite_eq_left h
theorem succ_identity_univ_top_identity {p} {j : Fin C.n} (h : ¬p j) : C.subUnivTopIdentity p j = C.c j.succ := ite_eq_right h

def zMemRange (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.grImpl.Sub ι :=
  CompleteMeasuredSubmoduleSystem.finrankBound C.submodule_system_bound (rel_distinct _ _) (detEqFromCols fun j => (C.subUnivTopIdentity p j).pow ι)

theorem sub_eq_cast_succ : C.aevalEqZeroIccSub (⊤ : C.grImpl.Sub ι) = detEqFromCols fun j => (C.c j.castSucc).pow ι :=
  CompleteMeasuredSubmoduleSystem.lift_eq_cast_succ.trans (sub_identity_transition_map _)
theorem above_eq_low : C.aevalEqZeroIccSub (⊥ : C.grImpl.Sub ι) = detEqFromCols fun j => (C.c j.succ).pow ι :=
  CompleteMeasuredSubmoduleSystem.lift_eq_succ.trans (sub_identity_transition_map _)

theorem lift_identity_sub_identity_gt (p : Fin C.n → Prop) : C.aevalEqZeroIccSub (C.zMemRange ι p) = detEqFromCols fun j => (C.subUnivTopIdentity p j).pow ι := by
  refine (CompleteMeasuredSubmoduleSystem.lift_identity_to_submodule_system _).trans ?_
  rw [sub_identity_transition_map, sub_identity_transition_map, inf_eq_left.2 (monotone_sub_le fun j => span_bound_left (C.cast_succ_bound_univ_top_identity p j)),
    sup_eq_left.2 (monotone_sub_le fun j => span_bound_left (C.succ_bound p j))]

theorem injective_sub_submodule_system_eq (p : Fin C.n → Prop) : (C.zMemRange Unit p).pow ι = C.zMemRange ι p := by
  refine C.injective_sub (SubmoduleSystem.Sub.ext fun x => (CompleteMeasuredSubmoduleSystem.lift_iff_univ_top_identity _ x).trans ?_)
  change (∀ i, _ ∈ (C.aevalEqZeroIccSub (C.zMemRange Unit p)).1) ↔ _
  simp only [lift_identity_sub_identity_gt, iff_iff_sub_sub, aeval_mem_submodule_fix_sub, forall_const]
  exact forall_comm

theorem le_antisymm_sup_le_eq_z_mem_range (p q : Fin C.n → Prop) : C.zMemRange ι p ⊔ C.zMemRange ι q = C.zMemRange ι fun j => p j ∨ q j := by
  refine C.injective_sub ?_
  rw [above_identity, lift_identity_sub_identity_gt, lift_identity_sub_identity_gt, lift_identity_sub_identity_gt, le_antisymm_sup_le_gt]
  refine congrArg detEqFromCols (funext fun j => ?_)
  rw [← le_antisymm_sup_le_eq]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [subUnivTopIdentity, hp, hq, C.coeff_le_card j]

theorem injective_sub_above_identity_gt (p q : Fin C.n → Prop) : C.zMemRange ι p ⊓ C.zMemRange ι q = C.zMemRange ι fun j => p j ∧ q j := by
  refine C.injective_sub ?_
  rw [above_identity_icc_sub, lift_identity_sub_identity_gt, lift_identity_sub_identity_gt, lift_identity_sub_identity_gt, sub_gt_transition_map]
  refine congrArg detEqFromCols (funext fun j => ?_)
  rw [← sub_submodule_eq]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [subUnivTopIdentity, hp, hq, C.coeff_le_card j]

theorem top_identity_univ_top_identity {p : Fin C.n → Prop} (h : ∀ j, p j) : C.zMemRange ι p = ⊤ :=
  C.injective_sub (by simp only [lift_identity_sub_identity_gt, sub_eq_cast_succ, C.cast_succ_identity_finite_mass_systems (h _)])
theorem bot_identity_univ_top_identity {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.zMemRange ι p = ⊥ :=
  C.injective_sub (by simp only [lift_identity_sub_identity_gt, above_eq_low, C.succ_identity_univ_top_identity (h _)])

theorem induction_on_empty_mem_univ_top_identity (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.zMemRange ι (· = j) = C.zMemRange ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.bot_identity_univ_top_identity]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, le_antisymm_sup_le_eq_z_mem_range]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem le_antisymm_sup_le_eq_univ_top_identity (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.subFiniteMassSystems ι S = C.subFiniteMassSystems ι S ⊓ C.zMemRange ι p ⊔ C.subFiniteMassSystems ι S ⊓ C.zMemRange ι q := by
  refine le_antisymm (C.valuation_le_one_icc_sub.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [above_identity, above_identity_icc_sub, above_identity_icc_sub, cast_succ_identity_univ_top_identity, lift_identity_sub_identity_gt, lift_identity_sub_identity_gt, sub_gt_transition_map, sub_gt_transition_map, le_antisymm_sup_le_gt]
  refine monotone_sub_le fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.succ_le_cast_succ_univ_top_identity j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.cast_succ_identity_finite_mass_systems e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.cast_succ_identity_finite_mass_systems e]))

def univTopIdentity (v : Fin C.n → ℝ) : C.grImpl.F := L2Filtration.algebraicIndependentAlgebraic Finset.univ (fun j => C.zMemRange Unit (· = j)) v (by
  simpa [C.top_identity_univ_top_identity] using C.induction_on_empty_mem_univ_top_identity (ι := Unit) Finset.univ fun _ => True)

theorem step_identity_step (v : Fin C.n → ℝ) (a : ℝ) : (C.univTopIdentity v).step a = C.zMemRange Unit fun j => a ≤ v j := by
  rw [univTopIdentity, L2Filtration.step_identity_univ_top_identity, induction_on_empty_mem_univ_top_identity]; simp

theorem step_identity_finite_mass_systems (v : Fin C.n → ℝ) (a : ℝ) : (subFiniteMassSubmoduleSystemSub ι (C.univTopIdentity v)).step a = C.zMemRange ι fun j => a ≤ v j := by
  rw [step_identity_finite_mass_submodule_system_sub, step_identity_step, injective_sub_submodule_system_eq]

theorem is_compl_gt {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.zMemRange ι fun j => a ≤ v j) (C.zMemRange ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, injective_sub_above_identity_gt]
    exact C.bot_identity_univ_top_identity fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, le_antisymm_sup_le_eq_z_mem_range]
    exact C.top_identity_univ_top_identity fun j => (le_total a (v j)).imp_right neg_le_neg

theorem matrix_finite_range_gt (v : Fin C.n → ℝ) : L2Filtration.IsOpposite (C.univTopIdentity v) (C.univTopIdentity fun j => -v j) :=
  L2Filtration.matrix_in_proof_shift_is_compl ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [step_identity_step, step_identity_step]; exact C.is_compl_gt ha

theorem matrix_finite_range_gt_univ_top_identity (v : Fin C.n → ℝ) : L2Filtration.IsOpposite (subFiniteMassSubmoduleSystemSub ι (C.univTopIdentity v)) (subFiniteMassSubmoduleSystemSub ι (C.univTopIdentity fun j => -v j)) :=
  L2Filtration.matrix_in_proof_shift_is_compl ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [step_identity_finite_mass_systems, step_identity_finite_mass_systems]; exact C.is_compl_gt ha

theorem step_identity_le_total_gt_univ_top_identity (v : Fin C.n → ℝ) (S : M.Sub ι) :
    L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι (C.univTopIdentity v)) (subFiniteMassSubmoduleSystemSub ι (C.univTopIdentity fun j => -v j)) (C.subFiniteMassSystems ι S) :=
  ((C.matrix_finite_range_gt_univ_top_identity v).s_eq_step_shift_is_compl _).2 fun a _ => by
    rw [step_identity_finite_mass_systems, step_identity_finite_mass_systems]
    exact C.le_antisymm_sup_le_eq_univ_top_identity S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem step_identity_le_total_gt (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    L2Filtration.PairingsCancelAt (C.univTopIdentity v) (C.univTopIdentity fun j => -v j) (C.subFiniteMassSystems Unit S) :=
  ((C.matrix_finite_range_gt v).s_eq_step_shift_is_compl _).2 fun a _ => by
    rw [step_identity_step, step_identity_step]
    exact C.le_antisymm_sup_le_eq_univ_top_identity S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem step_condition_identity_univ_top_identity {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.step_condition_steps_closed V = C.univTopIdentity v := by
  refine L2Filtration.ext (funext fun a => C.injective_sub ?_)
  rw [step_identity_step, lift_identity_sub_identity_gt]
  refine (C.cast_succ_identity_univ_top_identity _).trans (congrArg detEqFromCols (funext fun j => ?_))
  simp only [u_identity_univ_top_identity]
  rcases le_or_gt a (v j) with e | e
  · rw [C.cast_succ_identity_finite_mass_systems e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.coeff_le_card j)]
  · rw [C.succ_identity_univ_top_identity e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem injective_sub_app_eq {G : Type} [Group G] {a : ClosedAppSubAppData G M} {b : ClosedAppSubAppData G C.grImpl}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, CompleteMeasuredSubmoduleSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteMeasuredSubmoduleSystem.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.linearMapIff g (C.univTopIdentity v) = C.univTopIdentity v := by
  refine L2Filtration.ext (funext fun t => C.injective_sub ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.aevalEqZeroIccSub _) = C.aevalEqZeroIccSub _
  rw [step_identity_step, lift_identity_sub_identity_gt, SubmoduleSystem.Hom.app_identity_transition_map]
  refine congrArg detEqFromCols (funext fun j => ?_)
  rw [SubmoduleSystem.Hom.app_identity_measured_systems, subUnivTopIdentity, apply_ite ((a.hom g).app Unit), ha, ha]
end FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData

end ArithmeticProofFramework
