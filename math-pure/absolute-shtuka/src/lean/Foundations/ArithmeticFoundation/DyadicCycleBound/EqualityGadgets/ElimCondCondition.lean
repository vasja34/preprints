-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.MaskRightNeZeroOfMul

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

namespace mvPowerSeriesImpIntermediateField
variable {n J z : ℕ}

def existsNumberFieldFinrank (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev SnocLast (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def condElimCondCondition (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma enc_eq_a {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => mv_polynomial_identity_sign_type_acc n ((existsNumberFieldFinrank l).symm y), fun a => existsNumberFieldFinrank l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [mv_polynomial_identity_sign_type_acc]
  · by_cases hr : r < l
    · simp [mv_polynomial_identity_sign_type_acc, hr]
    · simp [mv_polynomial_identity_sign_type_acc, hr, ha r hr]

def inlCond (n p : ℕ) (ch : Option Bool) (e : SnocLast n) : F := adjoinEqTop (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < condElimCondCondition n p b)
def inrElimCondCondition (n : ℕ) (ch : Option Bool) (e : SnocLast n) : F := adjoinEqTop (ch = none ∧ ∃ k, e.1 = .inr k)

lemma inl_cond_le_cond (p : ℕ) (b : Bool) : wt (inlCond n p (some b)) ≤ condElimCondCondition n p b := by
  refine (card_le_card_of_injOn (t := range (condElimCondCondition n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' heImpl k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@p_iff Val.aevalEqZeroSValid _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, k1Impl, -⟩ := (@p_iff Val.aevalEqZeroSValid _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, k2Impl, -⟩ := (@p_iff Val.aevalEqZeroSValid _).1 (mem_filter.1 heImpl).2
    exact Prod.ext (k1Impl.trans k2Impl.symm) (Fin.ext k)
lemma inl_cond_eq_zero (p : ℕ) : wt (inlCond n p none) = 0 := by simp [wt, inlCond]
lemma inr_eq_zero_elim_cond_condition (b : Bool) : wt (inrElimCondCondition n (some b)) = 0 := by simp [wt, inrElimCondCondition]
lemma inr_le_mul_elim_cond_condition : wt (inrElimCondCondition n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' heImpl k => ?_).trans_eq (by simp)
  obtain ⟨-, a, k1Impl⟩ := (@p_iff Val.aevalEqZeroSValid _).1 (mem_filter.1 he).2
  obtain ⟨-, b, k2Impl⟩ := (@p_iff Val.aevalEqZeroSValid _).1 (mem_filter.1 heImpl).2
  simp only [k1Impl, k2Impl, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [k1Impl, k2Impl, k.1]) k.2

lemma sign_type_submodule {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : SignTypeCondition (weierstrassCurveSubmodule := fun _ => X) resultantIffRoots ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (SnocLast n → F) → SignType, ∀ x, (t x : SubmoduleAddMonoidAlgebraFrame) =
      ∑ d : Fin 4 → SnocLast n → F, adjoinEqTop (MaskCondition (inlCond n p) d) * ∏ v, (T v (x v) (d v) : SubmoduleAddMonoidAlgebraFrame) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have hLdNonneg : ∀ s, ld s = condElimCondCondition n p (normLeC s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 e3Impl using fun s => enc_eq_a (n := n) (l := ld s) (by
    rw [hLdNonneg]; cases normLeC s <;> simp [condElimCondCondition, hp])
  let matrix_le_pow_norm_flags : SnocLast n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < condElimCondCondition n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, matrix_le_pow_norm_flags e → d e = 0 then A v x fun s => dec s fun r => d (.inl (normLeC s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : SubmoduleAddMonoidAlgebraFrame) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : SubmoduleAddMonoidAlgebraFrame) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (condValCondition v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, cond_eq_s] using congrFun₂ k (zModMaskRightNeZeroOfMul s) (.inl (normLeC s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra hNeInProof
    have hc := prod_identity_indep (left_ne_zero_of_mul hNeInProof)
    have hz : ∀ v e, matrix_le_pow_norm_flags e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hNeInProof) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (zModMaskRightNeZeroOfMul s) (.inl (normLeC s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (zModMaskRightNeZeroOfMul s) (.inl (normLeC s), r)) s = fun r => d (zModMaskRightNeZeroOfMul s) (.inl (normLeC s), r) :=
      fun s => e3Impl s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← hLdNonneg])
    simp only [Sum.elim_inl, k, cond_eq_b]
    by_cases hr : r < condElimCondCondition n p b
    · refine hc (some b) _ (one_identity_equivalence_loc ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := cond_eq_s (condValCondition v b)
      rwa [cond_eq_b] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [one_identity_equivalence_loc, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (condValCondition v (normLeC s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, resultantIffRoots s b = v) → condValCondition v (normLeC s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [hLdNonneg, cond_eq_b]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@p_iff Val.aevalEqZeroSValid _).1 hm
      exact congrArg (H y · r) hl

def signTypeElimCondCondition (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : SnocLast n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma inr_eq_mono (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → SnocLast n → F, adjoinEqTop (MaskCondition (inrElimCondCondition n) d) * ∏ v, mono i (signTypeElimCondCondition f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [one_identity_equivalence_loc, one_mul]
    · simp [signTypeElimCondCondition, Fin.prod_univ_four, mono_eq_submodule_eval_distinct_eq_comap_submodule]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra hNeInProof
    have hc := prod_identity_indep (left_ne_zero_of_mul hNeInProof)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul hNeInProof) v (mem_univ _)
    simp only [signTypeElimCondCondition, mono_identity_equality_gadgets] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (prod_identity_indep (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (one_identity_equivalence_loc ⟨rfl, k, rfl⟩) v k trivial).trans ((prod_identity_indep (left_ne_zero_of_mul (hz k))).2 r)

def elimInrElimCondCondition (st : BsImpl J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => adjoinEqTop (∃ a, st = .inr (some (c, a)))) fun b => cond b (adjoinEqTop (∃ j, st = .inl j)) (adjoinEqTop (st = .inr none))
def ElimCondCondition (κ : ℕ) (s : ThreeSymbols) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma elim_inr_iff_elim_cond_condition {Bl : Type} [Fintype Bl] (κ : ℕ) (s : ThreeSymbols) (st : Bl → BsImpl J z) :
    (∀ k, ElimCondCondition κ s k (wt fun b => elimInrElimCondCondition (st b) k)) ↔ CharZeroConditionAccTerm κ s st := by
  have h1 : ∀ c, (wt fun b => elimInrElimCondCondition (st b) (.inl c)) = mulEqZero st c := fun c => by
    simp only [wt, mulEqZero, elimInrElimCondCondition, Sum.elim_inl, @p_iff Val.aevalEqZeroSValid]
  have h2 : (wt fun b => elimInrElimCondCondition (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, elimInrElimCondCondition, @p_iff Val.aevalEqZeroSValid]
  have h3 : (wt fun b => elimInrElimCondCondition (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, elimInrElimCondCondition, @p_iff Val.aevalEqZeroSValid]
  rcases s with _ | _ | _ <;>
    simp only [ElimCondCondition, CharZeroConditionAccTerm, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma is_right_le_mul {Bl : Type} [Fintype Bl] {κ : ℕ} {st : Bl → BsImpl J z} (h : CharZeroConditionAccTerm κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold mulEqZero at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have h6Impl := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e h6Impl
  · fin_cases c <;> simp_all

theorem exists_den_cof {B : FamElimInrDepNilData (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : MaskedFourVertexModel (BsImpl J z) (SnocLast n) (Fin 3 ⊕ Bool) (Fin n), S.flag = elimInrElimCondCondition ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => existsNumberFieldFinrank n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => sign_type_submodule (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => existsNumberFieldFinrank n (x v) then (1, 0) else (0, 0)) fun d => B.signType lo hi d.1 d.2 fun v => existsNumberFieldFinrank n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, FamElimInrDepNilData.signType, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => inlCond n (p j)) fun _ => inrElimCondCondition n, elimInrElimCondCondition, fun v => Sum.elim
    (fun j x d => (T j v (existsNumberFieldFinrank n x) d, if v = 0 then -B.h j else 0)) fun o => signTypeElimCondCondition (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [MaskedFourVertexModel.term, FamElimInrDepNilData.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [mono_eq_submodule i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, mono_eq_submodule_eval_distinct_eq_comap_submodule]
    · refine (inr_eq_mono i (f o) x).trans ?_
      rcases o with _ | d
      · exact (mono_identity_equality_gadgets ..).trans (by rw [mono_eq_submodule_eval_distinct_eq_comap_submodule]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (inl_cond_le_cond _ false) (inl_cond_le_cond _ true)).trans (by simp only [condElimCondCondition, cond]; omega)
    · simp [inr_eq_zero_elim_cond_condition]
  · rintro (j | o)
    · exact (inl_cond_eq_zero _).le
    · exact inr_le_mul_elim_cond_condition
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, signTypeElimCondCondition]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end mvPowerSeriesImpIntermediateField
end
end ArithmeticProofFramework.DyadicCycleBound
