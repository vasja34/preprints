-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.Shift

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def SubmoduleCondition (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → normedFieldEqNorm (fun t => c o (some t)) < B

lemma SubmoduleCondition.range_eq_d {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : SubmoduleCondition B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : PlaceConditionAddGtCard Ψ) : SubmoduleCondition B (rangeEqD Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := exists_place e
  rw [place_eq_shift hΨ c ho] at e ⊢
  exact h o e

lemma dist_bound_identity_post_carrier (σ : J ≃ J) (p : J → Prop) : dist_bound_power_estimates (fun s => p (σ s)) = dist_bound_power_estimates p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma dist_bound_identity_sorting_by_keys {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, dist_bound_power_estimates (fun a => p (g, a)) = dist_bound_power_estimates p := by
  simp only [dist_bound_power_estimates, card_filter, Fintype.sum_prod_type]

def arithmeticActionPostCarrier {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := arithmeticActionImpl (valuationLeOne b s.1)

lemma dist_bound_eq_arithmetic_action {π : ℕ} {γ : Fin b → F} (h : normedFieldEqNorm γ < B) :
    π ≤ dist_bound_power_estimates fun s : Fin B × Fin π => arithmeticActionPostCarrier b s = arithmeticActionImpl γ := by
  rw [← dist_bound_identity_arithmetic_action_impl]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg arithmeticActionImpl (a_identity_sum_fin_eq_sum_range_extend_injective rfl).symm⟩)

lemma injective_arithmetic_action {γ γ' : Fin b → F} (h : arithmeticActionImpl γ = arithmeticActionImpl γ') : γ = γ' := funext (arithmetic_action_iff_arithmetic_action.1 h).2

section
variable {ValuationCondition : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def inlBound (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → BinaryVector T) (c : BinaryVector T × J → Option (Fin b) → F) :
    BinaryVector T × J → Option (BinaryVector T × (J ⊕ J')) :=
  addGtCard d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma none_distinct {k : BinaryVector T → J → Option (Fin b) → F} {c : BinaryVector T × J → Option (Fin b) → F}
    {φ : BinaryVector T → J → Option (J ⊕ J')} (h : ∀ g, MatrixAlgCondition (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → BinaryVector T)
    (o : BinaryVector T × J) (e : c o none = 1) : addGtCard d φ o ≠ none := by
  simpa [addGtCard] using (h o.1).total o.2 e

lemma inl_bound_ne_dist_bound (h1 : ∀ k c, DistBoundArithmeticActionCondition B q k c → ValuationCondition k c) (h2 : ∀ k c, ValuationCondition k c → MatrixAlgCondition k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, SCondition e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → BinaryVector T)
    {c : BinaryVector T × J → Option (Fin b) → F} (hc : SubmoduleCondition B c) :
    (∀ g, ValuationCondition (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ PlaceConditionAddGtCard (inlBound φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → inlBound φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * dist_bound_power_estimates (fun s => rangeEqD (inlBound φ σ (shift e m ι) c) c (g, s) = arithmeticActionImpl γ) ≤
      ∑ j ∈ range m, dist_bound_power_estimates (fun a => c (g - ι j, a) = arithmeticActionImpl γ) + m * m := by
  have g1 : ∀ g, ValuationCondition (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [dist_bound_identity_post_carrier _ fun a => c (g, a) = arithmeticActionImpl γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, PlaceConditionAddGtCard.add_gt_card fun g => (g2 g).inj, none_distinct g2 _, fun γ g => ?_⟩
  exact (dist_bound_le_range e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => dist_bound_identity_post_carrier _ fun a => c (g - ι j, a) = arithmeticActionImpl γ))
end

abbrev PostCarrier (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem aeval_identity_post_carrier {c₁ : ℕ} (hM : SubalgebraConditionArithmeticAction c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (ValuationCondition : (BinaryVector T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (BinaryVector T × Fin B × Fin π → Option (Fin b) → F) → BinaryVector T × Fin B × Fin π →
        Option (BinaryVector T × PostCarrier (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : BinaryVector T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | normedFieldEqNorm (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, normedFieldEqNorm (k o) < B) → ValuationCondition (fun o => arithmeticActionImpl (k o)) ∧ PlaceConditionAddGtCard (Ψ fun o => arithmeticActionImpl (k o)) ∧
          (∀ o, Ψ (fun o => arithmeticActionImpl (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => arithmeticActionImpl (k o)) o = some (g, .inl (.inl (.inl s))) → normedFieldEqNorm (k o) = s.1) ∧
      ValuationConditionInlCondition (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) ValuationCondition Ψ := by
  obtain ⟨c, hS⟩ := data_at hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have hJImpl : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have realPostCarrier : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have w1Impl : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, ValuationCondition, φ, s1, -, s3Impl, s4Impl, cardGt⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (hJImpl ▸ realPostCarrier) (hJImpl ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (hJImpl.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, hZDistinct⟩ := exists_s_condition_submodule (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := i_identity_shift (show T / 2 + (T - T / 2) = T by omega)
  have inlGt := ((cardGt.sorted hZDistinct).add_gt_card (shift e (2 ^ (T / 2)) ι₁)).aeval_identity_inl_elim_inl
    (((cardGt.sorted hZDistinct).add_gt_card (shift e (2 ^ (T - T / 2)) ι₂)).aeval_identity_inl_elim_inl ((cardGt.is_local_ring_identity (arithmeticActionPostCarrier b)).add_gt_card 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [hJImpl]; gcongr; omega), fun k k1Impl k2Impl => ?_, inlGt.mono ?_⟩
  swap
  · simp only [hJImpl, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have a4Impl := Nat.mul_le_mul_left (B * π) a1
    have ackBoundPostCarrier := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 a4Impl ackBoundPostCarrier ⊢
    nlinarith
  have analyticAtInProof : SubmoduleCondition B fun o => arithmeticActionImpl (k o) := fun o _ => k2Impl o
  obtain ⟨g1, i1_impl, t1, n1⟩ := inl_bound_ne_dist_bound s3Impl s4Impl hσ (Nat.two_pow_pos (T / 2)) ι₁ analyticAtInProof
  have l1 := analyticAtInProof.range_eq_d i1_impl
  obtain ⟨g2, i2_impl, t2, n2Impl⟩ := inl_bound_ne_dist_bound s3Impl s4Impl hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have l2_impl := l1.range_eq_d i2_impl
  set Ψ₁ := inlBound φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => arithmeticActionImpl (k o)
  set x₁ := rangeEqD Ψ₁ fun o => arithmeticActionImpl (k o)
  set Ψ₂ := inlBound φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := rangeEqD Ψ₂ x₁
  have continuousLinearMapInProof : ∀ g, ValuationCondition (arithmeticActionPostCarrier b) fun a => x₂ (g, a) := fun g => s3Impl _ _ ⟨fun a => l2_impl (g, a), fun γ hγ => by
    have e0 : ∑ g, dist_bound_power_estimates (fun a => arithmeticActionImpl (k (g, a)) = arithmeticActionImpl γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [dist_bound_identity_sorting_by_keys fun o => arithmeticActionImpl (k o) = arithmeticActionImpl γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← dist_bound_identity_arithmetic_action_impl]
      exact (card_le_card fun o ho => by simpa using congrArg normedFieldEqNorm (injective_arithmetic_action (mem_filter.1 ho).2)).trans (k1Impl ⟨_, hγ⟩)
    have e1 := add_bound_shift (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (n2Impl γ) g
    have e2 := dist_bound_eq_arithmetic_action (π := π) hγ
    have e3Impl : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e4 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at e3Impl ⊢; omega
    rw [hJImpl]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have maxLeMaxRightMap := fun g => s4Impl _ _ (continuousLinearMapInProof g)
  refine ⟨⟨g1, g2, continuousLinearMapInProof⟩, i1_impl.aeval_identity_inl_elim_inl (i2_impl.aeval_identity_inl_elim_inl (PlaceConditionAddGtCard.add_gt_card fun g => (maxLeMaxRightMap g).inj)), fun o => aeval_identity_ne_none (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (place_eq_shift i1_impl _ hp) none
    exact aeval_identity_ne_none (t2 p a1) fun p' hp' => none_distinct maxLeMaxRightMap _ _ ((congrFun (place_eq_shift i2_impl _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (aeval_identity_iff_bind.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (aeval_identity_iff_bind.1 h)
    have := ((place_eq_shift i2_impl x₁ hp').trans (place_eq_shift i1_impl _ hp)).symm.trans ((maxLeMaxRightMap p'.1).key _ _ (lattice_eq_period_pair.1 h).1).1
    rw [injective_arithmetic_action this, k_identity (s.1.2.trans_le hb)]

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
