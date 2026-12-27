-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.LinearOrderKeyCondition
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace MulUnusedSectionVarsTheory.submoduleSortingByKeys
open hPowIdentitySumsOverCutAndInteriorCoordinates


abbrev IntegralBoundZMod (u : ℕ) := List (BinaryVector u × Fin u)
def integralBound {u} (b : ZMod 2) (p : BinaryVector u) : BinaryVector (u + 1) := Fin.cons b p
def lift {u} (L : IntegralBoundZMod u) : IntegralBoundZMod (u + 1) := L.map fun l => (integralBound 0 l.1, l.2.succ)
def toRingHomEqFinrank : ∀ u, IntegralBoundZMod u
  | 0 => []
  | u + 1 => (integralBound 1 0, 0) :: lift (toRingHomEqFinrank u)
def submodule_bound_card_bound : ∀ u, IntegralBoundZMod u
  | 0 => []
  | u + 1 => lift (submodule_bound_card_bound u) ++ (integralBound 1 1, 0) :: lift (toRingHomEqFinrank u)
def integralBoundLift : ∀ u, IntegralBoundZMod u
  | 0 => []
  | u + 1 => (integralBound 1 1, 0) :: lift (integralBoundLift u)
def val : ∀ {u}, BinaryVector u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}
lemma integral_bound_identity_step (a b) (p q : BinaryVector u) : integralBound a p + integralBound b q = integralBound (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma z_mod_cons_self_tail {P : BinaryVector (u + 1) → Prop} (h0 : ∀ p, P (integralBound 0 p)) (h1 : ∀ p, P (integralBound 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma f_mem_top_step (p : BinaryVector u) : val (integralBound 0 p) = val p := by simp [val, integralBound]
lemma maximal_ideal_eq_one (p : BinaryVector u) : val (integralBound 1 p) = 2 ^ u + val p := by simp [val, integralBound, ZMod.val_one]
lemma z_mod_eq_zero_step : (1 + 1 : ZMod 2) = 0 := by decide
lemma valuation_eq_one (p : BinaryVector u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : BinaryVector (u + 1)) = integralBound 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using z_mod_cons_self_tail <;> simp only [e, integral_bound_identity_step, z_mod_eq_zero_step, zero_add, f_mem_top_step, maximal_ideal_eq_one, pow_succ] <;>
      grind
lemma value_eq_zero_step : val (0 : BinaryVector u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def pairIdentityStep : IntegralBoundZMod u → (BinaryVector u → α) → BinaryVector u → α
  | [], it => it
  | l :: L, it => pairIdentityStep L (minMaxLinearOrderKeyCondition l it)
lemma pair_identity_identity_z_mod (L L' : IntegralBoundZMod u) (it : BinaryVector u → α) : pairIdentityStep (L ++ L') it = pairIdentityStep L' (pairIdentityStep L it) := by
  induction L generalizing it <;> simp [pairIdentityStep, *]
lemma key_pair_identity (L L' : IntegralBoundZMod u) (it : BinaryVector u → α) (h : ValuationSubringEquivPermToLexData key (L ++ L') it) :
    ValuationSubringEquivPermToLexData key L' (pairIdentityStep L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma min_max_identity (l : BinaryVector u × Fin u) (it : BinaryVector (u + 1) → α) (b) :
    (fun p => minMaxLinearOrderKeyCondition (integralBound 0 l.1, l.2.succ) it (integralBound b p)) = minMaxLinearOrderKeyCondition l fun p => it (integralBound b p) := by
  ext p; simp only [minMaxLinearOrderKeyCondition, integral_bound_identity_step, add_zero]; rfl
lemma pair_identity_identity_integral_bound_z_mod (L : IntegralBoundZMod u) (it : BinaryVector (u + 1) → α) (b p) :
    pairIdentityStep (lift L) it (integralBound b p) = pairIdentityStep L (fun p => it (integralBound b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [pairIdentityStep, ← min_max_identity]; exact ih _
lemma key_gt_integral_bound (L : IntegralBoundZMod u) (it : BinaryVector (u + 1) → α) (b) (h : ValuationSubringEquivPermToLexData key (lift L) it) :
    ValuationSubringEquivPermToLexData key L fun p => it (integralBound b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [integral_bound_identity_step, add_zero] using h.1 (integralBound b p), min_max_identity l it b ▸ ih _ h.2⟩
lemma integral_bound_eq_min (x p : BinaryVector u) (it : BinaryVector (u + 1) → α) :
    minMaxLinearOrderKeyCondition (integralBound 1 x, 0) it (integralBound 0 p) = min (it (integralBound 0 p)) (it (integralBound 1 (p + x))) := by
  simp only [minMaxLinearOrderKeyCondition, integral_bound_identity_step, zero_add]; exact if_pos rfl
lemma step1_impl (x p : BinaryVector u) (it : BinaryVector (u + 1) → α) :
    minMaxLinearOrderKeyCondition (integralBound 1 x, 0) it (integralBound 1 p) = max (it (integralBound 1 p)) (it (integralBound 0 (p + x))) := by
  simp only [minMaxLinearOrderKeyCondition, integral_bound_identity_step, z_mod_eq_zero_step]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma max_nonneg_step (l) (it : BinaryVector u → α) (p) : ∃ q, minMaxLinearOrderKeyCondition l it p = it q := by
  unfold minMaxLinearOrderKeyCondition; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma pair_identity_identity_step (L : IntegralBoundZMod u) (it : BinaryVector u → α) (p) : ∃ q, pairIdentityStep L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (minMaxLinearOrderKeyCondition l it); exact (max_nonneg_step l it q).imp fun _ => e.trans
lemma pair_identity_identity_tensor_valuation_metrics (L : IntegralBoundZMod u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : BinaryVector u → α) (p) :
    ∃ q, it p = pairIdentityStep L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = minMaxLinearOrderKeyCondition l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [minMaxLinearOrderKeyCondition, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def MatrixZModConditionStep (it : BinaryVector u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def MatrixStepTensorValuationMetrics (it : BinaryVector u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma algebraic_independent_algebraic {L : IntegralBoundZMod u} (ih : ∀ it : BinaryVector u → α, MatrixStepTensorValuationMetrics it → MatrixZModConditionStep (pairIdentityStep L it)) (it : BinaryVector (u + 1) → α)
    (h0 : MatrixStepTensorValuationMetrics fun p => it (integralBound 0 p)) (h1 : MatrixStepTensorValuationMetrics fun p => it (integralBound 1 p))
    (h : ∀ t p q, t ≤ it (integralBound 0 p) → t ≤ it (integralBound 1 q)) : MatrixZModConditionStep (pairIdentityStep (lift L) it) := by
  intro p q
  induction p using z_mod_cons_self_tail with
  | h0 p =>
    induction q using z_mod_cons_self_tail with
    | h0 q => simpa only [f_mem_top_step, pair_identity_identity_integral_bound_z_mod] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := pair_identity_identity_step L (fun p => it (integralBound 0 p)) p
      obtain ⟨_, e'⟩ := pair_identity_identity_step L (fun p => it (integralBound 1 p)) q
      rw [pair_identity_identity_integral_bound_z_mod, pair_identity_identity_integral_bound_z_mod, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using z_mod_cons_self_tail with
    | h0 q => rw [f_mem_top_step, maximal_ideal_eq_one]; have := valuation_eq_one q; omega
    | h1 q => simpa only [maximal_ideal_eq_one, pair_identity_identity_integral_bound_z_mod, add_le_add_iff_left] using ih _ h1 p q

lemma z_mod_matrix_step (u) : ∀ it : BinaryVector u → α, MatrixStepTensorValuationMetrics it → MatrixZModConditionStep (pairIdentityStep (toRingHomEqFinrank u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : BinaryVector u, val p < 2 ^ u := fun p => by have := valuation_eq_one p; omega
    refine algebraic_independent_algebraic ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [integral_bound_eq_min, step1_impl, add_zero, le_min_iff, le_max_iff, H, f_mem_top_step, maximal_ideal_eq_one]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma MatrixZModConditionStep.finrank_bound_sparse_compaction {it : BinaryVector u → α} (h : MatrixZModConditionStep it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := valuation_eq_one p; omega)⟩

lemma z_mod_pair_identity (u) : ∀ it : BinaryVector u → α, MatrixZModConditionStep (pairIdentityStep (submodule_bound_card_bound u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [submodule_bound_card_bound, pair_identity_identity_z_mod]
    refine algebraic_independent_algebraic (z_mod_matrix_step u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (integralBound 0 p)).finrank_bound_sparse_compaction t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (integralBound 1 p)).finrank_bound_sparse_compaction t <;>
      simp only [integral_bound_eq_min, step1_impl, le_min_iff, le_max_iff, pair_identity_identity_integral_bound_z_mod, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := valuation_eq_one p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := valuation_eq_one p; omega⟩
    · have := valuation_eq_one p; have := valuation_eq_one q; omega

lemma z_mod_key (hk : Monotone key) (u) : ∀ it : BinaryVector u → α, MatrixZModConditionStep it → ValuationSubringEquivPermToLexData key (integralBoundLift u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (integralBound 0 p) ≤ it (integralBound 1 q) := fun p q => h _ _ (by
      rw [f_mem_top_step, maximal_ideal_eq_one]; have := valuation_eq_one p; omega)
    rw [show minMaxLinearOrderKeyCondition (integralBound 1 1, 0) it = it from funext (z_mod_cons_self_tail (fun p => by rw [integral_bound_eq_min, min_eq_left (le ..)])
      fun p => by rw [step1_impl, max_eq_left (le ..)])] at h2
    have g0Impl := ih _ (fun p q e => h _ _ (by rwa [f_mem_top_step, f_mem_top_step])) (key_gt_integral_bound _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [maximal_ideal_eq_one, maximal_ideal_eq_one]; omega)) (key_gt_integral_bound _ _ 1 h2)
    have cr : ∀ p q, key (it (integralBound 0 p)) = key (it (integralBound 1 q)) → it (integralBound 0 p) = it (integralBound 1 q) :=
      fun p q e => by
        have a := hk (h (integralBound 0 p) (integralBound 0 (0 + 1)) (by
          rw [f_mem_top_step, f_mem_top_step]; have := valuation_eq_one p; have := valuation_eq_one (0 : BinaryVector u); rw [value_eq_zero_step] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (integralBound 1 0) (integralBound 1 q) (by rw [maximal_ideal_eq_one, maximal_ideal_eq_one, value_eq_zero_step]; omega))
        have d := h1 (integralBound 1 0)
        simp only [integral_bound_identity_step, z_mod_eq_zero_step] at d
        exact (g0Impl _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact z_mod_cons_self_tail (fun p => z_mod_cons_self_tail (g0Impl p) (cr p)) fun p =>
      z_mod_cons_self_tail (fun q e => (cr q p e.symm).symm) (g1 p)

theorem exists_s_condition_submodule : hPowIdentitySumsOverCutAndInteriorCoordinates.LinearOrderKeyCondition := by
  intro u
  have lm : ∀ u, (toRingHomEqFinrank u).length = u := fun u => by induction u <;> simp [toRingHomEqFinrank, lift, *]
  have natDegreeEqQ : ∀ u, (integralBoundLift u).length = u := fun u => by induction u <;> simp [integralBoundLift, lift, *]
  have leCiSupBddAboveRangeLe : ∀ u, (submodule_bound_card_bound u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [submodule_bound_card_bound, lift, lm]; nlinarith
  have polynomialMvPolynomialElimCenterInvariant : ∀ {u} {L : IntegralBoundZMod u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have zModMatrix : ∀ u, ∀ l ∈ toRingHomEqFinrank u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [toRingHomEqFinrank]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, polynomialMvPolynomialElimCenterInvariant ih⟩
  have sumLeIsNonarchimedean : ∀ u, ∀ l ∈ submodule_bound_card_bound u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [submodule_bound_card_bound]
    | succ u ih => exact List.forall_mem_append.2 ⟨polynomialMvPolynomialElimCenterInvariant ih, List.forall_mem_cons.2 ⟨rfl, polynomialMvPolynomialElimCenterInvariant (zModMatrix u)⟩⟩
  refine ⟨submodule_bound_card_bound u ++ integralBoundLift u, by rw [List.length_append, natDegreeEqQ]; nlinarith [leCiSupBddAboveRangeLe u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := pair_identity_identity_tensor_valuation_metrics _ (sumLeIsNonarchimedean u) it p; obtain ⟨q, e'⟩ := pair_identity_identity_tensor_valuation_metrics _ (sumLeIsNonarchimedean u) it q
    rw [e, e']; exact z_mod_key hk u _ (z_mod_pair_identity u it) (key_pair_identity _ _ _ h) p q
  · induction submodule_bound_card_bound u ++ integralBoundLift u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := max_nonneg_step l it p; obtain ⟨q, e'⟩ := max_nonneg_step l it q
      rw [e, e']; exact h p q

end MulUnusedSectionVarsTheory.submoduleSortingByKeys
