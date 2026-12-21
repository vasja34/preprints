-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ValCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

namespace mvPowerSeriesImpIntermediateField

lemma mono_eq_submodule (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : SubmoduleAddMonoidAlgebraFrame) * mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
lemma mono_eq_submodule_eval_distinct_eq_comap_submodule (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : SubmoduleAddMonoidAlgebraFrame) := by
  rw [mono_eq_submodule, mono, Finsupp.single_zero]; exact mul_one _
lemma mono_eq_zero (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by simp [mono]
lemma mono_identity_equality_gadgets (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = adjoinEqTop p * mono i a := by
  by_cases h : p <;> simp [h, mono_eq_zero]

def SubmoduleMonoCondition (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, CompCondition (g · k)) → HasSubmoduleBound 1 fun x => mono i (ψ (g x))

structure FinSignTypeAttributeData where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] FinSignTypeAttributeData.fin

lemma exists_card_intermediate_field {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → FinSignTypeAttributeData) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.SrcCompatAevalIffTgtData i φ → ∀ m, SubmoduleMonoCondition V i (T m).ψ := by
  obtain ⟨selImpl⟩ : Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin 8 → F) → M, ∀ m, dec (selImpl m) = m := ⟨_, Function.leftInverse_invFun selImpl.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine submodule_in_proof_const (HasSubmoduleBound.matrix_eq_aeval hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (selImpl m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact CompCondition.dite_true_dite_false_gt (fun _ => hg _) fun _ => CompCondition.const _
    · exact CompCondition.const _
  · have key : ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (selImpl m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))

def evalDistinctEqComapSubmodule {subalgebraEvalDistinctEqComapSubmodule E : Type} (f : (subalgebraEvalDistinctEqComapSubmodule → F) → E → F) (y : subalgebraEvalDistinctEqComapSubmodule ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma value_eq_zero_eval_distinct_eq_comap_submodule {subalgebraEvalDistinctEqComapSubmodule E : Type} (f : (subalgebraEvalDistinctEqComapSubmodule → F) → E → F) (y : subalgebraEvalDistinctEqComapSubmodule ⊕ E → F) : (evalDistinctEqComapSubmodule f y).2 = 0 := by
  unfold evalDistinctEqComapSubmodule; split_ifs <;> rfl
lemma mono_identity_eval_distinct_eq_comap_submodule {subalgebraEvalDistinctEqComapSubmodule E : Type} (i : ℕ) (f : (subalgebraEvalDistinctEqComapSubmodule → F) → E → F) (c : subalgebraEvalDistinctEqComapSubmodule → F) (a : E → F) :
    mono i (evalDistinctEqComapSubmodule f (Sum.elim c a)) = adjoinEqTop (a = f c) :=
  (mono_identity_equality_gadgets ..).trans (by rw [mono_eq_submodule_eval_distinct_eq_comap_submodule]; exact mul_one _)

variable [V : Val] {ι subalgebraEvalDistinctEqComapSubmodule E Bl J : Type} {s i : ℕ}

lemma submodule_gt_elim [Nonempty ι] [Fintype Bl] [Fintype E] {f : (subalgebraEvalDistinctEqComapSubmodule → F) → E → F} (hf : SubmoduleMonoCondition V i (evalDistinctEqComapSubmodule f))
    {cd : (ι → F) → Bl → subalgebraEvalDistinctEqComapSubmodule → F} (hc : ∀ b k, CompCondition (cd · b k)) {Φ : (ι ⊕ Bl × E → F) → SubmoduleAddMonoidAlgebraFrame} (h : HasSubmoduleBound s Φ) :
    HasSubmoduleBound (card (Bl × E) + (card Bl + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := submodule_gt_prod fun b : Bl => hf (ι ⊕ Bl × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).support_eq_algebra_map Sum.inl, CompCondition.exists_arithmetic_abelian_heights _])
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card (h1.mul h)) (by simp)) fun x => ?_
  simp only [mono_identity_eval_distinct_eq_comap_submodule, Sum.elim_inl, Sum.elim_inr, prod_identity]
  rw [← sum_identity_bool (fun p : Bl × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]

lemma submodule_gt_eval_distinct_eq_comap_submodule [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) (Q : ℕ → Prop) :
    HasSubmoduleBound (4000 * (card J + 1)) fun x => adjoinEqTop (Q (wt (a x))) := by
  have h1 : card J < 2 ^ (Nat.log 2 (card J) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (Nat.log 2 (card J) + 1) ≤ 2 * card J + 2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3 : Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_star_cast_gt_condition_mono (w := l + 1) (fun j => (ha j).support_eq_algebra_map Sum.inl) fun k => CompCondition.exists_arithmetic_abelian_heights (.inr k))
    (submodule_card_sum_fin_eq_sum_range_extend_injective (fun k => CompCondition.exists_arithmetic_abelian_heights (.inr k)) fun o => adjoinEqTop (Q (normedFieldEqNorm o)))) (fun x => valuationLeOne (l + 1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨a_identity_sum_fin_eq_sum_range_extend_injective h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have : normedFieldEqNorm (valuationLeOne (l + 1) (wt (a x))) = wt (a x) := k_identity ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩

lemma submodule_gt_out [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, CompCondition (act · j)) (hvImpl : ∀ j, CompCondition (val · j))
    (ho : ∀ j, CompCondition (out · j)) : HasSubmoduleBound (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      adjoinEqTop (∀ o, out x o = submoduleGtAct (act x · = 1) (val x) (ε o)) := by
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (act_out_matrix_add_bound ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => hvImpl j) fun j _ => ho _) ?_) fun x => propext_exacts_eq ?_
  · rw [pow_succ' (σ + 2) 2]
    rw [mul_assoc (10 ^ 5 * (card J + N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, unfold_extend_iff_eq, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]

omit V in
lemma value_eq_zero_equality_gadgets [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : submoduleGtAct (a · = 1) v n = 0 :=
  @value_eq_zero_arg_comp Val.aevalEqZeroSValid _ _ _ _ _ _ _ (by unfold wt at h; convert h)

omit V in
lemma iff_val_trans_le [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, submoduleGtAct (a · = 1) v (ε o) = submoduleGtAct (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@unfold_exacts_eq_sum_fin_eq_sum_range_extend_injective Val.aevalEqZeroSValid _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨finrankLeMinpoly (a · = 1) j, (@card_lt_card_equiv_fin_lt Val.aevalEqZeroSValid _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @dif_pos_dif_neg_eq Val.aevalEqZeroSValid _ _ _ _ (a · = 1) _ _ hj] using this

end mvPowerSeriesImpIntermediateField
end
end ArithmeticProofFramework.DyadicCycleBound
