-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.InlElimInl

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {J : Type} [Fintype J] {b : ℕ}

def SubalgebraConditionArithmeticAction (c : ℕ) : Prop := ∀ (J subalgebraInrGt Kv : Type) [Fintype J] [Fintype subalgebraInrGt] [Fintype Kv] (q : ℕ), 0 < q →
  ∃ μ : (Bool × J × Option subalgebraInrGt → F) → J → Option J,
    (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
    (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
      ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
    (∀ k (γ : subalgebraInrGt → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
      q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
    HasSubmoduleBound (c * q ^ 2 * card J * (card subalgebraInrGt + card Kv + 1)) fun x : Bool × J × Option subalgebraInrGt ⊕ J ⊕ Bool × J × Kv → F =>
      adjoinEqTop ((∀ a, x (.inr (.inl a)) = adjoinEqTop (μ (fun p => x (.inl p)) a ≠ none)) ∧
        ∀ s v, x (.inr (.inr (true, s, v))) = existsMatrixFull (fun _ => 1) (μ fun p => x (.inl p))
          (fun a => x (.inr (.inr (false, a, v)))) (some s))

def arithmeticActionImpl (γ : Fin b → F) (t : Option (Fin b)) : F := t.elim 1 γ

lemma arithmetic_action_iff_arithmetic_action {r : Option (Fin b) → F} {γ : Fin b → F} : r = arithmeticActionImpl γ ↔ r none = 1 ∧ ∀ t, r (some t) = γ t := by
  simp [funext_iff, Option.forall, arithmeticActionImpl]

def dist_bound_power_estimates (p : J → Prop) : ℕ := #{a | p a}
lemma dist_bound_identity_arithmetic_action_impl (p : J → Prop) [DecidablePred p] : #{a | p a} = dist_bound_power_estimates p := by unfold dist_bound_power_estimates; congr

lemma dist_bound_identity_arithmetic_action {R : Type} (c k : J → R) (μ : J → Option J) (hμ : ∀ a s, μ a = some s → c a = k s) (r : R) :
    dist_bound_power_estimates (fun a => c a = r ∧ μ a = none) + dist_bound_power_estimates (k · = r) ≤ dist_bound_power_estimates (c · = r) + dist_bound_power_estimates fun s => k s = r ∧ ∀ a, μ a ≠ some s := by
  have h1 := card_filter_add_card_filter_not (s := ({a | c a = r} : Finset J)) fun a => μ a = none
  have h2 := card_filter_add_card_filter_not (s := ({s | k s = r} : Finset J)) fun s => ∀ a, μ a ≠ some s
  have h3 : #{s | k s = r ∧ ¬ ∀ a, μ a ≠ some s} ≤ #{a | c a = r ∧ ¬ μ a = none} := by
    refine card_le_card_of_surjOn (fun a => (μ a).getD a) fun s hs => ?_
    obtain ⟨e, n⟩ := (mem_filter.1 hs).2
    obtain ⟨a, ha⟩ := not_forall.1 n
    have ha := not_not.1 ha
    exact ⟨a, by simp [hμ a s ha, e, ha], by simp [ha]⟩
  simp only [filter_filter, dist_bound_identity_arithmetic_action_impl] at h1 h2 h3
  omega

lemma dist_bound_le_mul {B q m : ℕ} (S : J → Prop) (key : J → Fin b → F) (h1 : ∀ a, S a → normedFieldEqNorm (key a) < B)
    (h2 : ∀ γ, normedFieldEqNorm γ < B → q * dist_bound_power_estimates (fun a => S a ∧ key a = γ) ≤ m) : q * dist_bound_power_estimates S ≤ B * m := by
  rw [dist_bound_power_estimates, card_eq_sum_card_fiberwise (f := key) (t := {γ | normedFieldEqNorm γ < B}) fun a ha => by
    simpa using h1 a (by simpa using ha), mul_sum]
  simp only [filter_filter, dist_bound_identity_arithmetic_action_impl]
  refine (sum_le_card_nsmul _ _ m fun γ hγ => h2 γ (mem_filter.1 hγ).2).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_card_of_injOn normedFieldEqNorm (fun γ hγ => by simpa using hγ) injective_in_proof.injOn).trans (card_range B).le

lemma exp_identity_gt_arithmetic_action {N B q : ℕ} (hq : 0 < q) (hB : 0 < B) (hN : q ≤ N) : ∃ a ≤ N, N ≤ 2 ^ (Nat.log 2 q + 1) * a ∧
    q * a ≤ 3 * (B * N) ∧ ∀ n ≤ N, q * n ≤ B * (2 * N) → n ≤ a := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two q
  have h2 := Nat.div_mul_le_self (B * (2 * N)) q
  have h3 := Nat.lt_mul_div_succ (B * (2 * N)) hq
  have h4 := Nat.le_mul_of_pos_left N hB
  refine ⟨min N (B * (2 * N) / q + 1), min_le_left .., ?_, ?_, fun n h h' => le_min h ?_⟩
  · rcases min_choice N (B * (2 * N) / q + 1) with e | e <;> rw [e]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_trans (by nlinarith) (h3.le.trans (Nat.mul_le_mul_right _ h1.le))
  · nlinarith [Nat.mul_le_mul_left q (min_le_right N (B * (2 * N) / q + 1))]
  · exact ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])).trans (Nat.le_succ _)

structure MatrixAlgCondition {J' : Type} (k c : J → Option (Fin b) → F) (φ : J → Option (J ⊕ J')) : Prop where
  inj : PlaceConditionAddGtCard φ
  total : ∀ a, c a none = 1 → φ a ≠ none
  key : ∀ a s, φ a = some (.inl s) → c a = k s ∧ c a none = 1

def DistBoundArithmeticActionCondition (B q : ℕ) (k c : J → Option (Fin b) → F) : Prop := (∀ a, c a none = 1 → normedFieldEqNorm (fun t => c a (some t)) < B) ∧
  ∀ γ, normedFieldEqNorm γ < B → q * dist_bound_power_estimates (c · = arithmeticActionImpl γ) ≤ q * dist_bound_power_estimates (k · = arithmeticActionImpl γ) + card J

def SubmoduleValuationConditionConditionArithmeticAction {J' : Type} (Kv : Type) (s : ℕ) (ValuationCondition : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
    (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')) : Prop :=
  HasSubmoduleBound s fun x : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
    adjoinEqTop (ValuationCondition (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) ∧ ∀ p r, x (.inl (.inr p, r)) =
      valuationStrictBound (φ (fun a t => x (.inr (a, t))) fun a t => x (.inl (.inl a, .inl t))) (fun a => x (.inl (.inl a, r))) p)

def equivEqCard {J' : Type} (μ : J → Option J) (l : J → F) (ν : J → J') (a : J) : Option (J ⊕ J') :=
  (μ a).elim (if l a = 1 then some (.inr (ν a)) else none) fun s => some (.inl s)

section
variable {J' : Type} {μ : J → Option J} {l : J → F} {ν : J → J'} {a : J}
lemma inl_iff_arithmetic_action {s : J} : equivEqCard μ l ν a = some (.inl s) ↔ μ a = some s := by
  unfold equivEqCard
  cases μ a <;> simp
lemma inr_iff_arithmetic_action (h : l a = 1 → μ a = none) {j : J'} : equivEqCard μ l ν a = some (.inr j) ↔ l a = 1 ∧ ν a = j := by
  unfold equivEqCard
  cases e : μ a <;> simp_all
lemma inl_identity_sorting_by_keys (v : J → F) (s : J) : valuationStrictBound (equivEqCard μ l ν) v (.inl s) = valuationStrictBound μ v s := sum_identity_eq_add_gt_card fun _ => inl_iff_arithmetic_action
lemma inr_eq_sum (h : ∀ a, l a = 1 → μ a = none) (v : J → F) (j : J') :
    valuationStrictBound (equivEqCard μ l ν) v (.inr j) = ∑ a, adjoinEqTop (l a = 1 ∧ ν a = j) * v a := by
  simp only [sum_identity_add_gt_card, inr_iff_arithmetic_action (h _)]
end

theorem data_at {c₁ : ℕ} (hM : SubalgebraConditionArithmeticAction c₁) : ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (b B q T w : ℕ), 0 < q →
    0 < B → q ≤ card J → card J ≤ 2 ^ T → card Kv + b + T + 1 ≤ w →
    ∃ (J' : Type) (_ : Fintype J') (ValuationCondition : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
      (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * card J ∧ card J' ≤ c * q * card J ∧
      (∀ k c, DistBoundArithmeticActionCondition B q k c → ValuationCondition k c) ∧ (∀ k c, ValuationCondition k c → MatrixAlgCondition k c (φ k c)) ∧
      SubmoduleValuationConditionConditionArithmeticAction Kv (c * q ^ 2 * card J * w) ValuationCondition φ := by
  obtain ⟨c₂, hC⟩ := is_integral_to_subring
  refine ⟨2 * c₁ + 20 * c₂ + 4, fun J Kv _ _ b B q T w hq hB realPostCarrier hJImpl hw => ?_⟩
  obtain ⟨μ, μ1, μ2, hAbsLeIdentityArithmeticAction, hCondArithmeticAction⟩ := hM J (Fin b) (Option (Fin b) ⊕ Kv) q hq
  obtain ⟨a, a1, a2, a3, a4Impl⟩ := exp_identity_gt_arithmetic_action hq hB realPostCarrier
  obtain ⟨J', _, ν, hNeArithmeticAction, hLeAddLeftIdentity, hPowIdentityArithmeticAction⟩ := hC J (Option (Fin b) ⊕ Kv) _ a T a2 (a1.trans hJImpl)
  have hl : Nat.log 2 q < q := Nat.log_lt_self 2 hq.ne'
  let μ' := fun (k c : J → Option (Fin b) → F) => μ fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)
  let l := fun (k c : J → Option (Fin b) → F) (a : J) => (adjoinEqTop (c a none = 1 ∧ μ' k c a = none) : F)
  have hkeyImpl : ∀ k c a s, μ' k c a = some s → c a = k s ∧ c a none = 1 := fun k c a s e =>
    have := μ2 _ _ _ e
    ⟨funext fun t => t.rec (this.1.trans this.2.1.symm) this.2.2, this.1⟩
  have hl1Impl : ∀ k c a, l k c a = 1 → μ' k c a = none := fun k c a e => (p_iff.1 e).2
  refine ⟨J', inferInstance, fun k c => wt (l k c) ≤ a, fun k c => equivEqCard (μ' k c) (l k c) (ν (l k c)), ?_, ?_,
    fun k c ⟨h1, h2⟩ => ?_, fun k c h => ⟨?_, fun a e => ?_, fun a s e => hkeyImpl _ _ _ _ (inl_iff_arithmetic_action.1 e)⟩, ?_⟩
  · calc q * card J' ≤ q * (c₂ * (Nat.log 2 q + 1 + 1) * a) := by gcongr
      _ = c₂ * (Nat.log 2 q + 1 + 1) * (q * a) := by ring
      _ ≤ c₂ * (2 * (Nat.log 2 q + 1)) * (3 * (B * card J)) := by gcongr; omega
      _ = 6 * c₂ * (Nat.log 2 q + 1) * B * card J := by ring
      _ ≤ _ := by gcongr; omega
  · calc card J' ≤ c₂ * (2 * q) * card J := hNeArithmeticAction.trans (by gcongr; omega)
      _ = 2 * c₂ * q * card J := by ring
      _ ≤ _ := by gcongr; omega
  · refine a4Impl _ (card_le_univ _) ?_
    rw [wt, dist_bound_identity_arithmetic_action_impl]
    refine dist_bound_le_mul _ (fun a t => c a (some t)) (fun a e => h1 a (p_iff.1 e).1) fun γ hγ => ?_
    have e1 := Nat.mul_le_mul_left q (dist_bound_identity_arithmetic_action c k (μ' k c) (fun a s e => (hkeyImpl _ _ _ _ e).1) (arithmeticActionImpl γ))
    have e2 := h2 γ hγ
    have e3Impl := hAbsLeIdentityArithmeticAction (fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)) γ
    simp only [dist_bound_identity_arithmetic_action_impl, Bool.cond_true, Bool.cond_false, ← and_assoc, ← arithmetic_action_iff_arithmetic_action] at e3Impl
    have e4 : (fun a => l k c a = 1 ∧ (fun t => c a (some t)) = γ) = fun a => c a = arithmeticActionImpl γ ∧ μ' k c a = none := by
      ext a; simp only [l, p_iff, arithmetic_action_iff_arithmetic_action, funext_iff (g := γ)]; tauto
    rw [e4]
    simp only [μ', mul_add] at e1 ⊢
    omega
  · rintro a a' (s | j) e e'
    · exact μ1 _ _ _ _ (inl_iff_arithmetic_action.1 e) (inl_iff_arithmetic_action.1 e')
    · obtain ⟨e1, e2⟩ := (inr_iff_arithmetic_action (hl1Impl k c a)).1 e
      obtain ⟨e3Impl, e4⟩ := (inr_iff_arithmetic_action (hl1Impl k c a')).1 e'
      exact hLeAddLeftIdentity _ h e1 e3Impl (e2.trans e4.symm)
  · unfold equivEqCard
    cases e' : μ' k c a <;> simp [l, e, e']
  have n1 := hCondArithmeticAction.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun p => .inl (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) (Sum.elim (fun a => .inr (false, a))
      fun p => .inl (.inl (cond p.1 (.inr (.inl p.2.1)) (.inl p.2.1), p.2.2))))) fun _ => CompCondition.exists_arithmetic_abelian_heights _
  have n2Impl := hPowIdentityArithmeticAction.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun a => .inr (true, a)) fun p => .inl (.inl (p.1.map id .inr, p.2)))) fun _ => CompCondition.exists_arithmetic_abelian_heights _
  have toNNRealSubmodule := submodule_gt (ι := ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J) fun a : J =>
    submodule_gt_arg_comp (CompCondition.exists_arithmetic_abelian_heights (.inr (true, a))) (CompCondition.exists_arithmetic_abelian_heights (.inl (.inl (.inl a, .inl none)))) (CompCondition.exists_arithmetic_abelian_heights (.inr (false, a)))
      fun u v m => u = adjoinEqTop (v = 1 ∧ m ≠ 1)
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host n1 (submodule_gt_host toNNRealSubmodule n2Impl)) (fun x i => cond i.1
    (l (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2)
    (adjoinEqTop (μ' (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2 ≠ none))) fun x u => ?_) ?_
  · have e : (fun p : Bool × J × Option (Fin b) => x (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) =
        fun p => cond p.1 (x (.inr (p.2.1, p.2.2))) (x (.inl (.inl p.2.1, .inl p.2.2))) :=
      funext fun ⟨s, _⟩ => by cases s <;> rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Sum.map_inl, Sum.map_inr, id, e,
      Sum.forall (α := J) (β := J'), inl_identity_sorting_by_keys, inr_eq_sum (hl1Impl _ _)]
    set k := fun a t => x (.inr (a, t))
    set c := fun a t => x (.inl (.inl a, .inl t))
    change ((∀ a, u (false, a) = adjoinEqTop (μ' k c a ≠ none)) ∧ ∀ s v, _ = valuationStrictBound (μ' k c) _ s) ∧
      (∀ a, u (true, a) = adjoinEqTop (c a none = 1 ∧ _)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨e1, e2⟩, e3Impl, e4⟩
      have e5 : (fun a => u (true, a)) = l k c := funext fun a => by
        rw [e3Impl, e1]; simp only [l, ne_eq, p_iff, not_not]
      simp only [congrFun e5] at e4
      exact ⟨funext fun ⟨s, a⟩ => s.rec (e1 a) (congrFun e5 a), e4.1, e2, e4.2⟩
    · rintro ⟨rfl, e1, e2, e3Impl⟩
      exact ⟨⟨fun _ => rfl, e2⟩, fun a => by simp only [l, Bool.cond_true, Bool.cond_false, ne_eq, p_iff, not_not],
        e1, e3Impl⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have h1 : 2 ^ (Nat.log 2 q + 1) ≤ 2 * q := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
    have h2 : Nat.log 2 q ≤ T := (Nat.log_mono_right (realPostCarrier.trans hJImpl)).trans_eq (Nat.log_pow one_lt_two T)
    have h3 : card J * 1 ≤ card J * (q ^ 2 * w) := Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by omega))
    have h4 : c₁ * q ^ 2 * card J * (b + (b + 1 + card Kv) + 1) ≤ c₁ * q ^ 2 * card J * (2 * w) := by gcongr; omega
    have h5 : c₂ * (Nat.log 2 q + 1 + 1) * (2 ^ (Nat.log 2 q + 1) * a) * (b + 1 + card Kv + T + (Nat.log 2 q + 1) + 1) ≤
        c₂ * (2 * q) * (2 * q * card J) * (3 * w) := by gcongr <;> omega
    nlinarith [Nat.zero_le (c₂ * q ^ 2 * card J * w)]

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
