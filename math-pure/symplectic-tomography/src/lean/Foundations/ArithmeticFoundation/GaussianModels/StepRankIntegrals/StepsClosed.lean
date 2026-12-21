-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ExistsLogCard

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub RadialMetricAction

namespace FiniteMassSubmoduleSystem
section Classes
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {𝒲 matrixSubCardIdentity : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def StepConditionStepsClosed (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

theorem StepConditionStepsClosed.aeval_iff (c : SubmoduleSystem.ClosedImpl 𝒲) : StepConditionStepsClosed 𝒲 0 := fun a => by
  rw [L2Filtration.step_eq_bot]
  split_ifs
  exacts [c.cone_in_proof_systems_of_submodules Unit, c.bot Unit]
theorem StepConditionStepsClosed.smul (c : SubmoduleSystem.ClosedImpl 𝒲) {y : M.F} (hy : StepConditionStepsClosed 𝒲 y) (t : ℝ≥0) : StepConditionStepsClosed 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.value_eq_zero_radial_metric_action]; exact StepConditionStepsClosed.aeval_iff c
  · exact fun a => L2Filtration.step_bound_in_proof ht y a ▸ hy _
theorem StepConditionStepsClosed.mv_polynomial_polynomial_steps_closed (C : M.SubAntiAntitoneCastSuccLeSuccData) (c : Fin C.n → ℝ) {y : M.F} (hy : StepConditionStepsClosed 𝒲 y) :
    StepConditionStepsClosed (C.subHSInf 𝒲) (C.mv_polynomial_polynomial_steps_closed c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem StepConditionStepsClosed.step_condition_steps_closed (C : M.SubAntiAntitoneCastSuccLeSuccData) {y : M.F} (hy : StepConditionStepsClosed 𝒲 y) : StepConditionStepsClosed (C.subGaussianModels 𝒲) (C.step_condition_steps_closed y) :=
  fun _ => ⟨_, hy _, rfl⟩

def SubAntiAntitoneCastSuccLeSuccData.StepSubmoduleSystemCondition (C : M.SubAntiAntitoneCastSuccLeSuccData) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem SubAntiAntitoneCastSuccLeSuccData.StepSubmoduleSystemCondition.z_mod_iff {C : M.SubAntiAntitoneCastSuccLeSuccData} {z : M.F} (hC : C.StepSubmoduleSystemCondition z) (c : SubmoduleSystem.ClosedImpl 𝒲) (hz : StepConditionStepsClosed 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.cone_in_proof_systems_of_submodules Unit, c.bot Unit, hz a]
theorem exists_exacts_inl (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (c : Fin C.n → ℝ), C.StepSubmoduleSystemCondition T ∧ radius (C.mv_polynomial_polynomial_steps_closed c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := step_bound_in_proof_exists_log_card (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, RadialMetricAction.value_eq_zero_radial_metric_action, L2Filtration.step_eq_bot]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (L2Filtration.step_bound_in_proof h T a)⟩)]

variable (h : M.Indep 𝒲 matrixSubCardIdentity) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSubCardIdentity)
include h c c'
theorem Indep.elim_shift_eq {x y z : M.F} (hx : StepConditionStepsClosed 𝒲 x) (hy : StepConditionStepsClosed 𝒲 y) (hz : StepConditionStepsClosed matrixSubCardIdentity z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine L2Filtration.z_identity_add_identity_eq fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.sup_le_inf_le_inf_right_eq c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [n_identity] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.SubAntiAntitoneCastSuccLeSuccData} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem SubAntiAntitoneCastSuccLeSuccData.step_condition_identity_steps_closed (l : Fin C.n → ℝ) {y z : M.F} (hy : StepConditionStepsClosed 𝒲 y) (hz : StepConditionStepsClosed matrixSubCardIdentity z) :
    C.mv_polynomial_polynomial_steps_closed l (y ⊞₂ z) = C.mv_polynomial_polynomial_steps_closed l y ⊞₂ C.step_condition_steps_closed z := by
  rw [← C.l_bound, C.add_identity_step_rank_integrals l 0 fun j a b => SubAntiAntitoneCastSuccLeSuccData.low_inf_le_inf_left_le h c c' hC j (hy a) (hz b), add_zero]
theorem SubAntiAntitoneCastSuccLeSuccData.step_condition_identity_smul {y z : M.F} (hy : StepConditionStepsClosed matrixSubCardIdentity y) (hz : StepConditionStepsClosed matrixSubCardIdentity z) :
    C.step_condition_steps_closed (y ⊞₂ z) = C.step_condition_steps_closed y ⊞₂ C.step_condition_steps_closed z := by
  refine (L2Filtration.z_identity_sq_eq_sq_value_nonneg_le (fun a b => ?_) (by simp only [C.step_condition_identity_l2_filtration, L2Filtration.add_identity, le_refl])).symm
  rw [C.step_condition_eq_step, C.step_condition_eq_step, C.step_condition_eq_step, ← SubAntiAntitoneCastSuccLeSuccData.monotone_map_inf_le_eq_hs_inf h c c' hC (hy a) (hz b)]
  exact (C.subFiniteMassSystems Unit).monotone (L2Filtration.step_bound_in_proof_sq_eq_sq_value_nonneg_le y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (C : M.SubAntiAntitoneCastSuccLeSuccData) (l : Fin C.n → ℝ)
include hm

theorem SubAntiAntitoneCastSuccLeSuccData.sub_zero_sub_le {V : M.F} (hV : V.firstMoment = 0) : |C.existsLogCard l| ≤ radius (C.mv_polynomial_polynomial_steps_closed l V) := by
  have := L2Filtration.sq_eq_sq_value_nonneg_le (L := C.grImpl.Sub Unit) (C.top_identity_bot_le_eq.trans hm) (C.mv_polynomial_polynomial_steps_closed l V)
  rwa [C.sub_identity_exists_log_card, hV, zero_sub, abs_neg] at this

include hvImpl
theorem SubAntiAntitoneCastSuccLeSuccData.step_condition_identity_sub_anti_antitone_cast_succ_le_succ_data (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => C.mv_polynomial_polynomial_steps_closed l (y i)) β = jd v (fun i => C.step_condition_steps_closed (y i)) β - Fintype.card ρ * C.existsLogCard l := by
  have h₁ := card_bound_at_top_ge (C.top_identity_bot_le_eq.trans hm) hvImpl (C.mv_polynomial_polynomial_steps_closed l 0) (fun i => C.mv_polynomial_polynomial_steps_closed 0 (y i)) β
  have h₂ := card_bound_at_top_ge (C.top_identity_bot_le_eq.trans hm) hvImpl (C.mv_polynomial_polynomial_steps_closed (-l) 0) (fun i => C.mv_polynomial_polynomial_steps_closed l (y i)) β
  have e : C.existsLogCard (-l) = -C.existsLogCard l := by simp [SubAntiAntitoneCastSuccLeSuccData.existsLogCard]
  simp only [C.add_identity_exists_log_card, add_zero, neg_add_cancel, C.sub_identity_exists_log_card, L2Filtration.value_eq_zero_matrix_identity, e] at h₁ h₂
  simp only [C.l_bound] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.existsLogCard l| ≤ η)
include hη
theorem SubAntiAntitoneCastSuccLeSuccData.card_bound_steps_closed (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => C.mv_polynomial_polynomial_steps_closed l (y i)) β ≤ jd v y β + Fintype.card ρ * η := by
  have h₁ : jd v (fun i => C.step_condition_steps_closed (y i)) β ≤ jd v y β := integral_mono_integrable_le hm hvImpl C.mapLeCellBound y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.step_condition_identity_sub_anti_antitone_cast_succ_le_succ_data hm hvImpl]
  linarith
theorem SubAntiAntitoneCastSuccLeSuccData.card_bound_step_rank_integrals {T : M.F} (hT : T.firstMoment = 0) (sumLeMul : ∀ a, T.rankMeasure {a} = 0) (hC : C.StepSubmoduleSystemCondition T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ jd v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ jd v (fun i => C.mv_polynomial_polynomial_steps_closed l (y i)) β := by
  have h₁ : L ≤ jd v (fun i => C.step_condition_steps_closed (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (at_top_ge hm hvImpl hT sumLeMul C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.step_condition_identity_sub_anti_antitone_cast_succ_le_succ_data hm hvImpl]
  linarith
end Degree

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {𝒲 matrixSubCardIdentity : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure SubMassClosedStepsData (𝒲 matrixSubCardIdentity : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : FiniteMassSubmoduleSystem.{u} K
  mass : N.mass = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  subStepsClosed : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : SubmoduleSystem.ClosedImpl 𝒱
  closed' : SubmoduleSystem.ClosedImpl subStepsClosed
  indep : N.Indep 𝒱 subStepsClosed
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, StepConditionStepsClosed 𝒲 y → StepConditionStepsClosed 𝒱 (G y)
  steps' : ∀ y, StepConditionStepsClosed matrixSubCardIdentity y → StepConditionStepsClosed subStepsClosed (G' y)
  small : radius (G (ϱ • T)) ≤ η
  qNeAeval : radius (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, GaussianRealCondition v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepConditionStepsClosed 𝒲 (y i)) → (∀ i, StepConditionStepsClosed matrixSubCardIdentity (y' i)) →
      jd v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ jd v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, GaussianRealCondition v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepConditionStepsClosed 𝒲 (y i)) → (∀ i, StepConditionStepsClosed matrixSubCardIdentity (y' i)) →
      (∀ (σ : ℝ≥0) i, StepConditionStepsClosed matrixSubCardIdentity (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ jd v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ jd v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem h_c_hl (hm : M.mass = 1) (h : M.Indep 𝒲 matrixSubCardIdentity) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSubCardIdentity) {T T' : M.F}
    (hT : StepConditionStepsClosed 𝒲 T) (hT' : StepConditionStepsClosed matrixSubCardIdentity T') (m₀ : T.firstMoment = 0) (m₀' : T'.firstMoment = 0) (sumLeMul : ∀ a, T.rankMeasure {a} = 0)
    (na' : ∀ a, T'.rankMeasure {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (SubMassClosedStepsData 𝒲 matrixSubCardIdentity T T' ϱ η) := by
  obtain ⟨C, l, hC, hl⟩ := exists_exacts_inl T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := exists_exacts_inl (C.step_condition_steps_closed T') ϱ hη
  have maxStepsClosed := hC.z_mod_iff c hT
  have hm₁ := C.top_identity_bot_le_eq.trans hm
  have h₁ : C.grImpl.Indep (C.subGaussianModels matrixSubCardIdentity) (C.subHSInf 𝒲) := Indep.symm (SubAntiAntitoneCastSuccLeSuccData.indep_in_proof_hs_inf h c maxStepsClosed)
  have c₁ := SubAntiAntitoneCastSuccLeSuccData.submodule_system_closed_hs_inf c maxStepsClosed
  have c₁' := SubAntiAntitoneCastSuccLeSuccData.submodule_system_closed h c c' maxStepsClosed
  have hHCIdentityStepsClosed := hC'.z_mod_iff c₁' (hT'.step_condition_steps_closed C)
  have subMembership : |C.existsLogCard l| ≤ η := (C.sub_zero_sub_le hm l (by rw [L2Filtration.mul_identity_matrix_identity, m₀, mul_zero])).trans hl
  have nBoundStepsClosed : |C'.existsLogCard l'| ≤ η :=
    (C'.sub_zero_sub_le hm₁ l' (by rw [L2Filtration.mul_identity_matrix_identity, C.step_condition_identity_l2_filtration, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, StepConditionStepsClosed 𝒲 y → StepConditionStepsClosed matrixSubCardIdentity y' →
      C'.step_condition_steps_closed (C.mv_polynomial_polynomial_steps_closed l y) ⊞₂ C'.mv_polynomial_polynomial_steps_closed l' (C.step_condition_steps_closed y') = C'.mv_polynomial_polynomial_steps_closed l' (C.mv_polynomial_polynomial_steps_closed l (y ⊞₂ y')) := fun hy hy' => by
    rw [SubAntiAntitoneCastSuccLeSuccData.step_condition_identity_steps_closed h c c' maxStepsClosed l hy hy', box_mid_identity_eq (C.mv_polynomial_polynomial_steps_closed l _),
      SubAntiAntitoneCastSuccLeSuccData.step_condition_identity_steps_closed h₁ c₁' c₁ hHCIdentityStepsClosed l' (hy'.step_condition_steps_closed C) (hy.mv_polynomial_polynomial_steps_closed C l), box_mid_identity_eq]
  refine ⟨{
    N := C'.grImpl
    mass := C'.top_identity_bot_le_eq.trans hm₁
    𝒱 := C'.subGaussianModels (C.subHSInf 𝒲)
    subStepsClosed := C'.subHSInf (C.subGaussianModels matrixSubCardIdentity)
    closed := SubAntiAntitoneCastSuccLeSuccData.submodule_system_closed h₁ c₁' c₁ hHCIdentityStepsClosed
    closed' := SubAntiAntitoneCastSuccLeSuccData.submodule_system_closed_hs_inf c₁' hHCIdentityStepsClosed
    indep := Indep.symm (SubAntiAntitoneCastSuccLeSuccData.indep_in_proof_hs_inf h₁ c₁' hHCIdentityStepsClosed)
    G y := C'.step_condition_steps_closed (C.mv_polynomial_polynomial_steps_closed l y)
    G' y := C'.mv_polynomial_polynomial_steps_closed l' (C.step_condition_steps_closed y)
    steps y hy := (hy.mv_polynomial_polynomial_steps_closed C l).step_condition_steps_closed C'
    steps' y hy := (hy.step_condition_steps_closed C).mv_polynomial_polynomial_steps_closed C' l'
    small := (C'.step_condition_identity _).trans_le hl
    qNeAeval := by rwa [C.step_condition_identity_step_rank_integrals]
    upper := fun hvImpl y y' β hy hy' => ?_
    lower := fun hvImpl y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.card_bound_steps_closed hm₁ hvImpl l' nBoundStepsClosed (fun i => C.mv_polynomial_polynomial_steps_closed l (y i ⊞₂ y' i)) β,
      C.card_bound_steps_closed hm hvImpl l subMembership (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.card_bound_step_rank_integrals hm₁ hvImpl l' nBoundStepsClosed ((C.step_condition_identity_l2_filtration T').trans m₀') (fun a => by rw [C.step_condition_identity_exists_log_card, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.step_condition_steps_closed T' ⊞₂ C.mv_polynomial_polynomial_steps_closed l (y i ⊞₂ y' i) = C.mv_polynomial_polynomial_steps_closed l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [SubAntiAntitoneCastSuccLeSuccData.step_condition_identity_steps_closed h c c' maxStepsClosed l (hy i) (hy' i), SubAntiAntitoneCastSuccLeSuccData.step_condition_identity_steps_closed h c c' maxStepsClosed l (hy i) (hs σ i),
        SubAntiAntitoneCastSuccLeSuccData.step_condition_identity_smul h c c' maxStepsClosed (hT'.smul c' σ) (hy' i), C.step_condition_identity_step_rank_integrals, box_mid_identity_eq (C.mv_polynomial_polynomial_steps_closed l _),
        box_mid_identity_eq (C.mv_polynomial_polynomial_steps_closed l _),
        h₁.elim_shift_eq c₁' c₁ ((hT'.step_condition_steps_closed C).smul c₁' σ) ((hy' i).step_condition_steps_closed C) ((hy i).mv_polynomial_polynomial_steps_closed C l)]
    simp only [e]
    refine C.card_bound_step_rank_integrals hm hvImpl l subMembership m₀ sumLeMul hC _ β fun τ => ?_
    simp only [fun i => (h.elim_shift_eq c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
