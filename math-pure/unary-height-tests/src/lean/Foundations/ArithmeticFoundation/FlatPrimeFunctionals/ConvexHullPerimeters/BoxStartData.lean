-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialLogBound
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.DataAt

@[expose] public section



open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (vleft)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlane} {q : A} {ϖ L : ℝ}

structure BoxStartData (k : A → EuclideanPlane) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem BoxStartData.value_nonneg_labelled_tensor (h : BoxStartData k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → EuclideanPlane) (ϖ : ℝ) : A ⊕ Fin 2 → EuclideanPlane := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem vleft_eq_range_box_start_data (h : BoxStartData k q ϖ) : vleft (hat k ϖ) - vleft k = ϖ / 2 - rangeConvexHullPerimeters k := by
  have h1 := vleft_eq_range_exists_flat k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← range_eq_vleft]
  ring

private def surjectiveIffValuation (ξ : E → ℝ) (L : ℝ) (k : A → EuclideanPlane) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : EuclideanPlane :=
  inlInrEquivPermRangeChainData ξ L p.1 + hat k ϖ p.2

private def tendstoGtElimDistinct (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem v_identity_box_start_data (v : Bool ⊕ E) : (tendstoGtElimDistinct q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem add_identity_box_start_data (h : BoxStartData k q ϖ) (v : Bool ⊕ E) :
    surjectiveIffValuation ξ L k ϖ (tendstoGtElimDistinct q v) = inlInrEquivPermRangeChainData ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [surjectiveIffValuation, tendstoGtElimDistinct, hat, inlInrEquivPermRangeChainData, h.right]
  · exact add_zero _

private theorem inl_identity_box_start_data : surjectiveIffValuation ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem eval_identity_le_polynomial (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) (hk : BoxStartData k q ϖ) :
    polynomialElimPos G (evalIdentityPostNode T) (surjectiveIffValuation ξ L k ϖ) (dataAt (setoidInProof T) {.inl true}ᶜ (setoidInProof T (.inl false))) ≤
      G.val (labelledTensor (subalgebraEquivPermRangeChainData T A) fun p => inlInrEquivPermRangeChainData ξ L p.1 + k p.2) + (ϖ / 2 - rangeConvexHullPerimeters k) * logEquivPermRangeChainData T (.inl false) := by
  let := mulActionElimCondition h
  have := elim_condition_mul_action_elim_condition h.ne
  have : Nonempty A := ⟨q⟩
  have chain := data_at_bound (Γ := Γ) G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (let_i_in_proof_mul_action_elim_condition h)
    (fun v _ => let_i_in_proof_convex_hull_perimeters h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : polynomialElimPos G (evalIdentityPostNode T) (surjectiveIffValuation ξ L k ϖ) (dataAt (setoidInProof T) {.inl true}ᶜ ⊤) ≤
        polynomialElimPos G (evalIdentityPostNode T) (fun p : (Bool ⊕ E) × A => inlInrEquivPermRangeChainData ξ L p.1 + k p.2) fun p => setoidInProof T p.1 := by
      refine polynomial_bound_imp_le G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [dataAt])]
    rw [polynomial_eq_eval_identity_mul_action_elim_condition, ← vleft_eq_range_box_start_data hk, log_eq_submodule_card]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) hvImpl ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hvImpl)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, setoid_bound_convex_hull_perimeters h e', absurd ((h.range e).1.trans hle) (by norm_num), setoid_bound_mul_action_elim_condition h hle]

private theorem integral_identity_bound_box_start_data (hξ : ∀ e, 0 ≤ ξ e) (hk : BoxStartData k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) -
      integralIdentity (surjectiveIffValuation ξ L k ϖ) (univ.image (tendstoGtElimDistinct q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := vleft_identity_hv_impl (inlInrEquivPermRangeChainData ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [inlInrEquivPermRangeChainData, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.value_nonneg_labelled_tensor])
  have h1 : integralIdentity (surjectiveIffValuation ξ L k ϖ) (univ.image (tendstoGtElimDistinct q)) ≤ vleft (inlInrEquivPermRangeChainData ξ (L + k q 1)) := integral_identity_le_vleft fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (add_identity_box_start_data hk v).symm⟩
  have h2 : vleft (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (inlInrEquivPermRangeChainData ξ (L + k q 1))) ≤
      integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) := vleft_le_integral_identity fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, inl_identity_box_start_data⟩, ⟨tendstoGtElimDistinct q v, by simp, add_identity_box_start_data hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [vleft_eq_pow_polynomial_log_bound hH, abs_neg, abs_of_nonneg hk.value_nonneg_labelled_tensor] at edge
  linarith

private theorem range_le_integral_identity (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : BoxStartData k q ϖ) (hL : 0 < L) :
    rangeEuclideanPlane k - k q 1 - vleft k * (Y / L) ^ 2 - vleft k * (ϖ / L) ≤
      integralIdentity (surjectiveIffValuation ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q))) -
        integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) := by
  have : Nonempty A := ⟨q⟩
  have logDiscrBoxStartData : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → EuclideanPlane := Function.update (inlInrEquivPermRangeChainData ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.value_nonneg_labelled_tensor
  have hAevalIffEval : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := vleft_bound_convex_hull_perimeters base (fun a => k a + -k q) (δ := vleft k) (hL.trans_le logDiscrBoxStartData) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, inlInrEquivPermRangeChainData, hϖ, hY, hξ, hAevalIffEval, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, vleft_eq_range]
      exact dist_bound_exists_flat (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) ≤
      vleft fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := integral_identity_le_vleft fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, inl_identity_box_start_data]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [add_identity_box_start_data hk]
      by_cases hvImpl : v = .inl true
      exacts [⟨none, by rw [hvImpl]; rfl⟩, ⟨some v, Function.update_of_ne hvImpl ..⟩]
  have h2 : vleft (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      integralIdentity (surjectiveIffValuation ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q))) := vleft_le_integral_identity fun i => by
    rcases i with v | a
    · by_cases hvImpl : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [inl_identity_box_start_data, hvImpl]; simp [base]⟩
      · exact ⟨tendstoGtElimDistinct q v, by simp, (add_identity_box_start_data hk v).trans (Function.update_of_ne hvImpl ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [surjectiveIffValuation, hat, inlInrEquivPermRangeChainData, hk.right]
      ring
  have hV := vleft_nonneg k
  have hH := hL.trans_le logDiscrBoxStartData
  have e1 : vleft k * (Y / (L + k q 1)) ^ 2 ≤ vleft k * (Y / L) ^ 2 := by gcongr
  have e2 : vleft k * (ϖ / (L + k q 1)) ≤ vleft k * (ϖ / L) := by gcongr
  rw [range_identity_exists_flat, PiLp.neg_apply] at top
  linarith

private theorem polynomial_le_eval_identity (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) (hk : BoxStartData k q ϖ) (hL : 0 < L) :
    G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ (L + k q 1))) + ϖ / 2 * logEquivPermRangeChainData T (.inl false) +
        (rangeEuclideanPlane k - k q 1 - vleft k * (Y / L) ^ 2 - vleft k * (ϖ / L)) * logEquivPermRangeChainData T (.inl true) ≤
      polynomialElimPos G (evalIdentityPostNode T) (surjectiveIffValuation ξ L k ϖ) (dataAt (setoidInProof T) {.inl true}ᶜ (setoidInProof T (.inl false))) := by
  let := mulActionElimCondition h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (tendstoGtElimDistinct q)
  have hS : ∀ v, tendstoGtElimDistinct q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (ElimCondition T) := fun p => if p ∈ S then setoidInProof T p.1 else ⊤
  have hκ : ∀ v, κ (tendstoGtElimDistinct q v) = setoidInProof T v := fun v => (ite_eq_left (hS v)).trans (by rw [v_identity_box_start_data])
  have hinv : ∀ p, TellCondition Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [let_i_in_proof_mul_action_elim_condition h _, setoid_in_proof_tell_setoid]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => x_identity_mul_action_elim_condition fun v => hκ v ▸ hx (tendstoGtElimDistinct q v)
  have start : polynomialElimPos G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ (L + k q 1)) (setoidInProof T) ≤ polynomialElimPos G (evalIdentityPostNode T) (surjectiveIffValuation ξ L k ϖ) κ :=
    polynomial_bound_imp_le G _ fun v => .inr ⟨tendstoGtElimDistinct q v, add_identity_box_start_data hk v, (hκ v).le⟩
  have corner := integral_identity_le_setoid G (surjectiveIffValuation ξ L k ϖ) (let_i_in_proof_equiv_perm_range_chain_data h) (eval_identity_ne_zero h.ne) hinv hsep
    (let_i_in_proof_mul_action_elim_condition h (.inl false)) (let_i_in_proof_convex_hull_perimeters h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := setoid_tell_setoid κ {(.inl false, .inr 0)} (setoidInProof T (.inl false))
  have top := integral_identity_le_setoid G (surjectiveIffValuation ξ L k ϖ) (κ := κ') (let_i_in_proof_equiv_perm_range_chain_data h) (eval_identity_ne_zero h.ne)
    (TellCondition.setoid_tell_setoid hinv (let_i_in_proof_mul_action_elim_condition h _) _) (fun x x' hx => hsep x x' fun p => setoid_bound_integral_identity κ _ _ p (hx p))
    (let_i_in_proof_mul_action_elim_condition h (.inl true)) (let_i_in_proof_convex_hull_perimeters h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (setoid_identity_trans κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((setoid_bound_integral_identity ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := inr_le G (evalIdentityPostNode T) (surjectiveIffValuation ξ L k ϖ) (κ := dataAt (setoidInProof T) {.inl true}ᶜ (setoidInProof T (.inl false)))
    (κ' := setoid_tell_setoid κ' (univ.image fun a => (.inl true, .inl a)) (setoidInProof T (.inl true))) fun p => by
      refine s_le_setoid (s_le_setoid ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [dataAt, tendstoGtElimDistinct, setoid_bound_convex_hull_perimeters h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, dataAt]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← log_eq_submodule_card] at corner top
  rw [polynomial_eq_eval_identity]
  linarith [mul_le_mul_of_nonneg_right (integral_identity_bound_box_start_data (fun e => (h.range e).1) hk hL.le) (log_nonneg_pow_le_log T (.inl false)),
    mul_le_mul_of_nonneg_right (range_le_integral_identity h.range h.valueNonnegBoxStartData hk hL) (log_nonneg_pow_le_log T (.inl true))]

theorem polynomial_bound_box_start_data (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) (hk : BoxStartData k q ϖ) (hL : 0 < L) :
    G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ (L + k q 1))) + rangeConvexHullPerimeters k * logEquivPermRangeChainData T (.inl false) +
        (rangeEuclideanPlane k - k q 1 - vleft k * (Y / L) ^ 2 - vleft k * (ϖ / L)) * logEquivPermRangeChainData T (.inl true) ≤
      G.val (labelledTensor (subalgebraEquivPermRangeChainData T A) fun p => inlInrEquivPermRangeChainData ξ L p.1 + k p.2) := by
  linarith [eval_identity_le_polynomial (L := L) h G hk, polynomial_le_eval_identity h G hk hL]

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
