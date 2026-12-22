-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.PowerEstimates
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.RelativeInequalityAt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)

noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

def SubmoduleElimConditionActUse {ι κ : Type} (TwoFamGenSymData : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → SubmoduleAddMonoidAlgebraFrame, SubmoduleValCondition s Φ ∧ ∀ x, TwoFamGenSymData x → ∀ b, Φ (Sum.elim x b) = adjoinEqTop (b = g x)

variable {ι κ μ : Type} {TwoFamGenSymData : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma SubmoduleCard.on (h : SubmoduleCard s a) : SubmoduleElimConditionActUse TwoFamGenSymData s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma SubmoduleElimConditionActUse.le {a' : (ι → F) → κ → F} (h : SubmoduleElimConditionActUse TwoFamGenSymData s a) (hs : s ≤ s') (e : ∀ x, TwoFamGenSymData x → a' x = a x) :
    SubmoduleElimConditionActUse TwoFamGenSymData s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, submodule_in_proof_arg_comp h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma SubmoduleElimConditionActUse.ext (h : SubmoduleElimConditionActUse TwoFamGenSymData s a) {Ψ : (κ ⊕ μ → F) → SubmoduleAddMonoidAlgebraFrame} (h' : SubmoduleValCondition s' Ψ)
    (e : ∀ x, TwoFamGenSymData x → ∀ b, Ψ (Sum.elim (a x) b) = adjoinEqTop (b = g x)) :
    SubmoduleElimConditionActUse TwoFamGenSymData (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (submodule_gt_ring h1 (Sum.map id .inl)).mul (submodule_gt_ring h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, one_identity_equivalence_loc rfl, one_mul]
    exact propext_exacts_eq (by simp [funext_iff, ← q])
  · rw [value_eq_zero_convex_hull_perimeters q, zero_mul, value_eq_zero_convex_hull_perimeters fun o => q (by rw [o]; rfl)]

lemma SubmoduleElimConditionActUse.add_gt_elim (h : SubmoduleElimConditionActUse TwoFamGenSymData s a) {f : (κ → F) → μ → F} (h' : SubmoduleCard s' f) (e : ∀ x, TwoFamGenSymData x → g x = f (a x)) :
    SubmoduleElimConditionActUse TwoFamGenSymData (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma SubmoduleElimConditionActUse.proj [Fintype κ] [Fintype μ] (h : SubmoduleElimConditionActUse TwoFamGenSymData s a) (r : μ → κ) :
    SubmoduleElimConditionActUse TwoFamGenSymData (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, submodule_card ((submodule_gt_ring h1 (Sum.map .inl id)).mul (submodule_gt_lie_subalgebra_lie_span (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .exists_arithmetic_abelian_heights _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sum_identity_bool, Sum.elim_inl, Sum.elim_inr]

lemma SubmoduleElimConditionActUse.submodule_frame_sign_type {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : SubmoduleElimConditionActUse TwoFamGenSymData s a)
    (matrixActUse : (κ → F) → Q → K → F) (detBound : (κ → F) → D → K → F) (vandermondeEqProd : (κ → F) → D → V → F)
    (lq : ∀ j k, CompCondition (matrixActUse · j k)) (ld : ∀ j k, CompCondition (detBound · j k)) (lv : ∀ j k, CompCondition (vandermondeEqProd · j k))
    {key : Z → K → F} (hkeyImpl : key.Injective) (val : (ι → F) → Z → V → F) (isAlgebraicIff : (ι → F) → Q → Z)
    (cardIdentityEqZero : (ι → F) → D → Z) (e1 : ∀ x, TwoFamGenSymData x → ∀ j, matrixActUse (a x) j = key (isAlgebraicIff x j))
    (e2 : ∀ x, TwoFamGenSymData x → ∀ j, detBound (a x) j = key (cardIdentityEqZero x j) ∧ vandermondeEqProd (a x) j = val x (cardIdentityEqZero x j))
    (e3Impl : ∀ x, TwoFamGenSymData x → ∀ j, ∃ d, cardIdentityEqZero x d = isAlgebraicIff x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    SubmoduleElimConditionActUse TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (isAlgebraicIff x p.1) p.2 := by
  refine h.ext (submodule_in_proof_arg_comp (cons_mv_polynomial (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (matrixActUse fun i => y (.inl i)) (detBound fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (vandermondeEqProd fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).support_eq_algebra_map _, (ld j k).support_eq_algebra_map _])
    (by rintro (j | j) k; exacts [.exists_arithmetic_abelian_heights _, (lv j k).support_eq_algebra_map _])) ?_) fun x hx b => propext_exacts_eq ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, hkeyImpl.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := e3Impl x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma SubmoduleElimConditionActUse.eval_distinct_elim [Fintype μ] (h : SubmoduleElimConditionActUse TwoFamGenSymData s g) (hG : SubmoduleCard s' fun x (_ : Unit) => adjoinEqTop (TwoFamGenSymData x)) :
    SubmoduleCard (1 + (s' + (10 * s + 10 * card μ))) fun x k => adjoinEqTop (TwoFamGenSymData x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : SubmoduleValCondition (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => adjoinEqTop ((fun k => y (.inl (.inr k))) = 0) :=
    submodule_gt_lie_subalgebra_lie_span (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .const _
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (SubmoduleCard.use (hG.support_eq_algebra_map (R := ι ⊕ μ) .inl)
    (submodule_identity_sum_fin_eq_sum_range_extend_injective (.exists_arithmetic_abelian_heights (.inr ())) (submodule_gt_ring h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, p_iff]
  by_cases q : TwoFamGenSymData fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma SubmoduleCard.submodule_gt_act_act_use {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, CompCondition (act · j))
    (hJImpl : card J < 2 ^ w) : SubmoduleCard (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => adjoinEqTop (wt (act x) ≤ n) := by
  have v : ∀ t, CompCondition fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have hc : ∀ (p : J → Prop) t, normedFieldEqNorm (valuationLeOne w (add_bound_sum_product_formulas p t)) = add_bound_sum_product_formulas p t := fun p t => k_identity ((card_le_univ _).trans_lt hJImpl)
  have hn : normedFieldEqNorm (valuationLeOne w (min n (card J))) = min n (card J) := k_identity ((min_le_right ..).trans_lt hJImpl)
  have hw : ∀ x, wt (act x) ≤ n ↔ add_bound_sum_product_formulas (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [add_bound_identity, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_add_bound (fun j => (ha j).support_eq_algebra_map fun i => .inl (.inl i)) fun t k => v (t, k))
    (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const w (fun k => v (.last _, k)) (fun k => CompCondition.const (valuationLeOne w (min n (card J)) k))
      (CompCondition.const 1) (CompCondition.exists_arithmetic_abelian_heights (.inl (.inr ()))))) (fun x p => valuationLeOne w (add_bound_sum_product_formulas (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, iff_a_identity]
  refine ⟨fun h => ⟨funext fun p => congrFun (injective_in_proof ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma SubmoduleCard.algeb_identity [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {lab : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    SubmoduleCard (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      adjoinEqTop ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ LevelReduction.ValuationCondition σ lab fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let repEqZero := fun j : Fin k × Bool => {r // lab r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (repEqZero j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : SubmoduleCard (∑ j, 20 * (card (repEqZero j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      adjoinEqTop (wt (fun r : repEqZero j => x (e r)) ≤ σ) :=
    submodule_in_proof_const (HasSubmoduleBound.prod_mem_card fun j => submodule_gt_ring (SubmoduleCard.submodule_gt_act_act_use (w := w) σ (act := fun x (r : repEqZero j) => x (e r)) (fun _ => .exists_arithmetic_abelian_heights _)
      (by have := Fintype.card_subtype_le fun r => lab r = some (i₀ + j.1, j.2); simp only [repEqZero]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prod_identity, funext_iff]
  have h2 := SubmoduleCard.submodule_gt_act_act_use (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(CompCondition.exists_arithmetic_abelian_heights _).map fun a => if ∃ r, e r = p then 0 else a, (CompCondition.exists_arithmetic_abelian_heights _).map (· + 1)])
    (by simp; omega)
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (SubmoduleCard.use (h1.support_eq_algebra_map (R := ι ⊕ Unit) .inl)
    (submodule_gt_ring h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => propext_exacts_eq ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => propext_exacts_eq ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : repEqZero j => x (e r)) = logLeFinrank lab (fun r => x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt logLeFinrank
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have b1_impl : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have b2_impl : ∀ p : Prop, (adjoinEqTop p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, b1_impl, b2_impl, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [logLeFinrank, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end ArithmeticProofFramework.DyadicCycleBound
