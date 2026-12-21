-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.IsSaturated

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

def subgroupEquivEval {α : Type} [Fintype α] (p : α → Prop) : ℕ := #{x | p x}
lemma dep_identity_cond_nonempty_of_card_le {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : subgroupEquivEval p = #{x | p x} := by
  unfold subgroupEquivEval; congr
lemma sum_identity_cond_nonempty_of_card_le {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : subgroupEquivEval p = ∑ x, if p x then 1 else 0 := by
  rw [dep_identity_cond_nonempty_of_card_le, card_filter]
lemma card_identity_sparse_compaction {α : Type} [Fintype α] (p : α → Prop) [Fintype {x // p x}] : subgroupEquivEval p = card {x // p x} :=
  (Fintype.card_of_subtype _ (by simp)).symm
lemma dep_le_pow {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} (f : β → α)
    (h : ∀ a, p a → ∃ b, q b ∧ f b = a) : subgroupEquivEval p ≤ subgroupEquivEval q :=
  card_le_card_of_surjOn f fun a ha => by simpa using h a (by simpa using ha)
@[simp] lemma card_identity_cond_nonempty_of_card_le {α : Type} [Fintype α] : subgroupEquivEval (fun _ : α => True) = card α := by simp [subgroupEquivEval]
@[simp] lemma value_eq_zero_cond_nonempty_of_card_le {α : Type} [Fintype α] : subgroupEquivEval (fun _ : α => False) = 0 := by simp [subgroupEquivEval]
lemma inl_eq_inr_cond_nonempty_of_card_le {α β : Type} (x : α ⊕ β) : (∃ a, x = .inl a) ∨ ∃ b, x = .inr b := by cases x <;> simp

structure ZeroRelativeInequalityAtSubmodule where
  W : Type
  [i1_impl : Fintype W] [i2_impl : Zero W]
  RelativeInequalityAt : ∀ Λ : Type, ((Λ → W) → SubmoduleAddMonoidAlgebraFrame) → Prop
  supportEqAlgebraMap : ∀ {Λ Λ' f}, RelativeInequalityAt Λ f → ∀ r : Λ → Option Λ', RelativeInequalityAt Λ' fun a => f fun i => (r i).elim 0 a
  eq : ∀ {Λ} (i j : Λ), RelativeInequalityAt Λ fun a => adjoinEqTop (a i = a j)
  coeff_eq_support : ∀ {Λ} (c : SubmoduleAddMonoidAlgebraFrame), c = 0 ∨ c = 1 → RelativeInequalityAt Λ fun _ => c
attribute [instance] ZeroRelativeInequalityAtSubmodule.i1_impl ZeroRelativeInequalityAtSubmodule.i2_impl
variable {𝓦 : ZeroRelativeInequalityAtSubmodule} {Λ Λ' ι V P J : Type} [Fintype V] {N N' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame}
lemma ZeroRelativeInequalityAtSubmodule.comp {f} (h : 𝓦.RelativeInequalityAt Λ f) (r : Λ → Λ') : 𝓦.RelativeInequalityAt Λ' fun a => f fun i => a (r i) :=
  𝓦.supportEqAlgebraMap h fun i => some (r i)

def EvalEqZeroCondNonemptyOfCardLe (en : P → Bool → V) (k : P ⊕ V) (v : V) : Prop := k.elim (fun p => ∃ b, en p b = v) (· = v)
def SubsemiringMvPolynomial (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (g : (V → Λ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (k : Θ → P ⊕ V) (h : C → V) (A : C → (Λ ⊕ Θ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame),
    card Θ + card C ≤ N ∧ (∀ p, subgroupEquivEval (k · = .inl p) ≤ n p) ∧ (∀ c, 𝓦.RelativeInequalityAt _ (A c)) ∧
    (∀ c x θ θ', (∀ t, EvalEqZeroCondNonemptyOfCardLe en (k t) (h c) → θ t = θ' t) → A c (Sum.elim x θ) = A c (Sum.elim x θ')) ∧
    ∀ x, g x = ∑ θ : Θ → 𝓦.W, ∏ c, A c (Sum.elim (x (h c)) θ)

lemma SubsemiringMvPolynomial.mono (h : SubsemiringMvPolynomial N en n g) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : SubsemiringMvPolynomial N' en n' g := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3⟩ := h
  exact ⟨Θ, C, _, _, k, h, A, h1.trans hc, fun p => (h2 p).trans (hn p), h3⟩
lemma SubsemiringMvPolynomial.congr (h : SubsemiringMvPolynomial N en n g) (e : ∀ x, g' x = g x) : SubsemiringMvPolynomial N en n g' := by rwa [funext e]
lemma SubsemiringMvPolynomial.inl_mem_inr [Fintype ι] {g : ι → (V → Λ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame} {n : ι → P → ℕ} {N : ι → ℕ}
    (h : ∀ i, SubsemiringMvPolynomial (N i) en (n i) (g i)) : SubsemiringMvPolynomial (∑ i, N i) en (fun p => ∑ i, n i p) fun x => ∏ i, g i x := by
  choose Θ C i1_impl i2_impl k h A h1 h2 h3 h4 h5 using h
  have e : ∀ i (x : Λ → 𝓦.W) (θ : (Σ i, Θ i) → 𝓦.W), (fun j => Sum.elim x θ (Sum.map id (Sigma.mk i) j))
      = Sum.elim x fun t => θ ⟨i, t⟩ := fun i x θ => by ext (j | j) <;> rfl
  refine ⟨Σ i, Θ i, Σ i, C i, inferInstance, inferInstance, fun t => k t.1 t.2, fun t => h t.1 t.2,
    fun c y => A c.1 c.2 fun j => y (j.map id (Sigma.mk c.1)), ?_, fun p => ?_,
    fun c => ZeroRelativeInequalityAtSubmodule.comp (h3 _ _) _, fun v x θ θ' H => ?_, fun x => ?_⟩
  · simp only [Fintype.card_sigma, ← sum_add_distrib]; exact sum_le_sum fun i _ => h1 i
  · rw [sum_identity_cond_nonempty_of_card_le, Fintype.sum_sigma]
    exact sum_le_sum fun i _ => sum_identity_cond_nonempty_of_card_le (fun t => k i t = .inl p) ▸ h2 i p
  · simp only [e]; exact h4 _ _ _ _ _ fun t b => H ⟨_, t⟩ b
  · simp only [h5, ← prod_eq_sum_tactic_sign_type, e, Fintype.prod_sigma]
lemma SubsemiringMvPolynomial.mul (h : SubsemiringMvPolynomial N en n g) (h' : SubsemiringMvPolynomial N' en n' g') :
    SubsemiringMvPolynomial (N + N') en (fun p => n p + n' p) fun x => g x * g' x := by
  simpa using SubsemiringMvPolynomial.inl_mem_inr (ι := Bool) (g := fun b => cond b g g') (n := fun b => cond b n n')
    (N := fun b => cond b N N') (by rintro (_ | _); exacts [h', h])
lemma SubsemiringMvPolynomial.det_log (v : V) {f : (Λ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame} (h : 𝓦.RelativeInequalityAt _ f) : SubsemiringMvPolynomial 1 en n fun x => f (x v) :=
  ⟨Empty, Unit, inferInstance, inferInstance, Empty.elim, fun _ => v, fun _ w => f fun i => w (.inl i),
    by simp, by simp [subgroupEquivEval], fun _ => ZeroRelativeInequalityAtSubmodule.comp h _, fun _ _ _ _ _ => rfl, fun x => by simp⟩
lemma SubsemiringMvPolynomial.hide_impl [Fintype Λ'] {g : (V → Λ ⊕ Λ' → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame} (h : SubsemiringMvPolynomial N en n g) (hm : Λ' → V) :
    SubsemiringMvPolynomial (card Λ' + N) en n fun x => ∑ y : Λ' → 𝓦.W, g fun v => Sum.elim (x v) fun l => if hm l = v then y l else 0 := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Λ' ⊕ Θ, C, inferInstance, _, Sum.elim (fun l => .inr (hm l)) k, h, fun c w => A c (Sum.elim (Sum.elim
    (fun i => w (.inl i)) fun l => if hm l = h c then w (.inr (.inl l)) else 0) fun t => w (.inr (.inr t))),
    by simp; omega, fun p => le_trans (dep_le_pow Sum.inr (by simp)) (h2 p), fun c => ?_, fun c x θ θ' H => ?_, fun x => ?_⟩
  · convert 𝓦.supportEqAlgebraMap (Λ' := Λ ⊕ Λ' ⊕ Θ) (h3 c) (Sum.elim (Sum.elim (fun i => some (.inl i)) fun l => if hm l = h c then
      some (.inr (.inl l)) else none) fun t => some (.inr (.inr t))) using 3 with w
    ext ((i | l) | t) <;> simp; split_ifs <;> rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h4 c _ _ _ fun t => H (.inr t)]
    congr 3; ext l; split_ifs with e; exacts [H (.inl l) e, rfl]
  · simp only [h5, inl_eq_sum]; rfl
lemma SubsemiringMvPolynomial.split {P' : Type} [Fintype P'] {m : ℕ} {e : Bool → V} {n' : P' → ℕ}
    (h : SubsemiringMvPolynomial N (fun _ : Unit => e) (fun _ => m) g) (hm : m ≤ ∑ p, n' p) : SubsemiringMvPolynomial N (fun _ : P' => e) n' g := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ : Nonempty ({t // k t = .inl ()} ↪ Σ p, Fin (n' p)) := Function.Embedding.nonempty_of_card_le
    (by simpa [← card_identity_sparse_compaction] using (h2 ()).trans hm)
  obtain ⟨k', a, b⟩ : ∃ k' : Θ → P' ⊕ V, (∀ t v, k t = .inr v → k' t = .inr v) ∧
      ∀ t e, k' t = .inl (f ⟨t, e⟩).1 := by
    choose k' hk using fun t => show ∃ u : P' ⊕ V, (∀ v, k t = .inr v → u = .inr v) ∧ ∀ e, u = .inl (f ⟨t, e⟩).1 by
      rcases inl_eq_inr_cond_nonempty_of_card_le (k t) with ⟨_, e⟩ | ⟨v, e⟩
      exacts [⟨.inl (f ⟨t, e⟩).1, by simp [e], fun _ => rfl⟩, ⟨.inr v, by simp [e], by simp [e]⟩]
    exact ⟨k', fun t => (hk t).1, fun t => (hk t).2⟩
  refine ⟨Θ, C, _, _, k', h, A, h1, fun p => ?_, h3, fun c x θ θ' H => h4 _ _ _ _ fun t ht => H t ?_, h5⟩
  · refine le_trans (dep_le_pow (q := fun t => (f t).1 = p) Subtype.val fun t ht => ?_)
      (le_trans (card_le_card_of_injOn (t := univ.image (Sigma.mk p)) f (fun t ht => ?_)
      f.injective.injOn) (card_image_le.trans (by simp)))
    · rcases e : k t with _ | v
      · exact ⟨⟨t, e⟩, by simpa [b t e] using ht, rfl⟩
      · simp [a t v e] at ht
    · obtain rfl : (f t).1 = p := by simpa using ht
      simp
  · rcases e : k t with _ | v <;> rw [e] at ht
    exacts [b t e ▸ ht, a t v e ▸ ht]

def Wf (𝓦 : ZeroRelativeInequalityAtSubmodule) (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (a b : J → V) : Prop :=
  ∀ (Λ : Type) (cl hContinuousEqContinuousOfFinite : J → Λ), SubsemiringMvPolynomial N en n fun x : V → Λ → 𝓦.W => adjoinEqTop (∀ j, x (a j) (cl j) = x (b j) (hContinuousEqContinuousOfFinite j))
variable {a b c : J → V} [Fintype J]
lemma Wf.mono (h : Wf 𝓦 N en n a b) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : Wf 𝓦 N' en n' a b :=
  fun _ _ _ => (h _ _ _).mono hc hn
lemma Wf.trans (h : Wf 𝓦 N en n a b) (h' : Wf 𝓦 N' en n' b c) :
    Wf 𝓦 (card J + (N + N')) en (fun p => n p + n' p) a c := fun Λ cl hContinuousEqContinuousOfFinite =>
  (((h _ (fun j => .inl (cl j)) .inr).mul (h' _ .inr fun j => .inl (hContinuousEqContinuousOfFinite j))).hide_impl b).congr fun x => by
    simp only [Sum.elim_inl, Sum.elim_inr, if_true, mul_identity_tactic_sign_type]
    exact (sum_identity_unit (fun y h j => (h.1 j).trans (h.2 j)) fun h =>
      ⟨_, ⟨h, fun _ => rfl⟩, fun y h => funext h.2⟩).symm
lemma Wf.card_gt_cond_nonempty_of_card_le (k : J → Option P) (hk : ∀ j, (k j).elim (a j = b j) fun p => ∃ o o', en p o = a j ∧ en p o' = b j) :
    Wf 𝓦 (3 * card J) en (fun p => subgroupEquivEval (k · = some p)) a b := fun Λ cl hContinuousEqContinuousOfFinite => by
  refine ⟨J, J × Bool, _, inferInstance, fun j => (k j).elim (.inr (a j)) .inl, fun c => cond c.2 a b c.1,
    fun c w => adjoinEqTop (w (.inl (cond c.2 cl hContinuousEqContinuousOfFinite c.1)) = w (.inr c.1)), by simp; omega, fun p => le_of_eq ?_,
    fun c => 𝓦.eq .., fun c x θ θ' H => ?_, fun x => ?_⟩
  · congr! 2 with j; dsimp only; cases k j <;> simp
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [H]
    have := hk c.1
    rcases c with ⟨j, _ | _⟩ <;> dsimp only at * <;> generalize k j = o at * <;> cases o <;>
      simp only [EvalEqZeroCondNonemptyOfCardLe, Option.elim, Sum.elim_inl, Sum.elim_inr, cond] at * <;> grind
  · simp only [prod_identity, Prod.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond]
    exact (sum_identity_unit (fun y h j => (h j).2.trans (h j).1.symm) fun h =>
      ⟨_, fun j => ⟨rfl, h j⟩, fun y h => funext fun j => (h j).1.symm⟩).symm

def RelativeInequalityAtElimCondition {U C : Type} [Fintype U] [Fintype C] {z : ℕ} (N : ℕ) (en : P → Bool → V) (n : P → ℕ)
    (g : (V → Λ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame) (cl : P × Fin z → U) (lv : V → U → Prop) (op : V → C → (Λ ⊕ U → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  (∀ v c, 𝓦.RelativeInequalityAt _ (op v c)) ∧ ∑ v, (subgroupEquivEval (lv v) + subgroupEquivEval (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : V → U → 𝓦.W, (∏ v, adjoinEqTop (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * adjoinEqTop (SubmoduleCompletion en n fun v s => y v (cl s))

lemma SubsemiringMvPolynomial.matrix_ack_membership [Fintype P] {z Z : ℕ} (h : SubsemiringMvPolynomial N en n g) (hn : ∀ p, n p ≤ z) (hZImpl : N ≤ Z) :
    ∃ lv, ∃ op : V → Fin Z → _, RelativeInequalityAtElimCondition (U := P × Fin z ⊕ Fin Z) (card V * N) en n g Sum.inl lv op := by
  haveI := Val.aevalEqZeroSValid
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ : Nonempty (Θ ↪ Fin Z) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f'⟩ : Nonempty (C ↪ Fin Z) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hr : ∀ t p, k t = .inl p → finrankLeMinpoly (k · = .inl p) t < n p := fun t p e =>
    (card_lt_card_equiv_fin_lt (S := (k · = .inl p)) e).trans_le (h2 p)
  choose e a1 a2 using fun t => show ∃ u : P × Fin z ⊕ Fin Z, (∀ v, k t = .inr v → u = .inr (f t)) ∧
      ∀ p (e : k t = .inl p), u = .inl (p, ⟨_, (hr t p e).trans_le (hn p)⟩) by
    rcases inl_eq_inr_cond_nonempty_of_card_le (k t) with ⟨p, e⟩ | ⟨v, e⟩
    exacts [⟨.inl (p, ⟨_, (hr t p e).trans_le (hn p)⟩), by simp [e], fun _ h => by
      cases e.symm.trans h; rfl⟩, ⟨.inr (f t), by simp, by simp [e]⟩]
  have he : e.Injective := fun t t' H => by
    rcases b : k t with p | v <;> rcases b' : k t' with p' | v'
    · rw [a2 _ _ b, a2 _ _ b'] at H
      obtain ⟨rfl, H⟩ := Prod.ext_iff.1 (Sum.inl.inj H)
      exact i_eq_j b b' (congrArg Fin.val H)
    · simp [a2 _ _ b, a1 _ _ b'] at H
    · simp [a1 _ _ b, a2 _ _ b'] at H
    · simpa [a1 _ _ b, a1 _ _ b'] using H
  let Q : V → _ → Prop := fun v s => ∃ t, e t = s ∧ EvalEqZeroCondNonemptyOfCardLe en (k t) v
  refine ⟨Q, fun v => Function.extend f' (fun c w => if h c = v then A c fun j => w (j.map id e) else 1) 1,
    fun v c => ?_, sum_le_card_nsmul _ _ _ fun v _ => le_trans (add_le_add ?_ ?_) h1, fun x => ?_⟩
  · simp only [Function.extend_def]; split_ifs
    exacts [ZeroRelativeInequalityAtSubmodule.comp (h3 _) _, 𝓦.coeff_eq_support 1 (.inr rfl), 𝓦.coeff_eq_support 1 (.inr rfl)]
  · exact (dep_le_pow e fun u ⟨t, a, _⟩ => ⟨t, trivial, a⟩).trans_eq card_identity_cond_nonempty_of_card_le
  · exact (dep_le_pow f' fun u hu => by_contra fun hh =>
      hu (Function.extend_apply' _ _ _ (by simpa using hh))).trans_eq card_identity_cond_nonempty_of_card_le
  let Y : (Θ → 𝓦.W) → V → _ → 𝓦.W := fun θ v s => if Q v s then Function.extend e θ 0 s else 0
  have hY : ∀ θ t v, EvalEqZeroCondNonemptyOfCardLe en (k t) v → Y θ v (e t) = θ t := fun θ t v b => by
    simp only [Y]; rw [if_pos ⟨t, rfl, b⟩, he.extend_apply]
  let hvImpl : Θ → V := fun t => (k t).elim (en · true) id
  have lieLeNorm : ∀ t, EvalEqZeroCondNonemptyOfCardLe en (k t) (hvImpl t) := fun t => by
    simp only [hvImpl]; cases k t; exacts [⟨true, rfl⟩, rfl]
  rw [h5]
  refine Fintype.sum_of_injective Y (fun θ θ' h => funext fun t => by
    rw [← hY θ t _ (lieLeNorm t), h, hY _ _ _ (lieLeNorm t)]) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra hNeInProof
    have b1_impl := prod_identity_indep (right_ne_zero_of_mul hNeInProof)
    have b2_impl := fun v => prod_identity_indep (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul hNeInProof) v (mem_univ v)))
    refine hy ⟨fun t => y (hvImpl t) (e t), funext₂ fun v s => ?_⟩
    by_cases hQ : Q v s
    · obtain ⟨t, rfl, b⟩ := hQ
      rw [hY _ _ _ b]
      rcases q : k t with p | u <;> simp only [hvImpl, q] at b ⊢
      · obtain ⟨_ | _, rfl⟩ := b
        exacts [a2 _ _ q ▸ (b1_impl p _ (hr t p q)).symm, rfl]
      · cases b; rfl
    · simp only [Y, if_neg hQ]; exact (b2_impl v s hQ).symm
  · have b1_impl : SubmoduleCompletion en n fun v s => Y θ v (.inl s) := fun p j _ => by
      by_cases ht : ∃ t, e t = .inl (p, j)
      · obtain ⟨t, ht⟩ := ht
        rcases q : k t with p' | u
        · obtain rfl : p' = p := by simp [a2 _ _ q] at ht; exact ht.1
          simp only [← ht]; rw [hY, hY] <;> exact q ▸ ⟨_, rfl⟩
        · simp [a1 _ _ q] at ht
      · simp only [Y]; rw [if_neg, if_neg] <;> exact fun ⟨t, h, _⟩ => ht ⟨t, h⟩
    simp only [b1_impl, one_identity_convex_hull_perimeters, mul_one]
    rw [prod_congr rfl fun (v : V) _ => by
      rw [propext_exacts_eq (iff_true_intro fun s hs => by simp [Y, hs]), one_identity_convex_hull_perimeters, one_mul], prod_comm]
    refine Fintype.prod_of_injective f' f'.injective _ _ (fun c hc => by
      simp [Function.extend_apply' _ _ _ hc]) fun c => ?_
    simp only [f'.injective.extend_apply, prod_ite_eq, mem_univ, if_true]
    rw [h4 c _ θ (fun t => Y θ (h c) (e t)) fun t b => (hY _ _ _ b).symm]
    congr 1; ext (j | j) <;> rfl
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
