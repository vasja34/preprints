-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.ValueEqZero
public import Mathlib.Data.Nat.Choose.Sum
public import TensorFoundation.TensorValuationMetrics.Push
public import TensorFoundation.TensorValuationMetrics.PowIdentity
public import TensorFoundation.TensorValuationMetrics.MvPolynomialPolynomial
public import TensorFoundation.TensorValuationMetrics.Matrix
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import TensorFoundation.TensorValuationMetrics.Module
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset


variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : DerivationConstLinOrdCases K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def detNeAlgebraMap (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  adjoinEqTop (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def valuationLtIsAlgebraic (φ : DerivationConstLinOrdCases K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (matrixSubIsClosedIInter (detNeAlgebraMap K Bool Q))) / Real.log 2

lemma SubmoduleAddSubmonoid.matrix_bound_sym_mul (h : SubmoduleAddSubmonoid φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (matrixSubIsClosedIInter (detNeAlgebraMap K X Q)) ≤ φ (matrixSubIsClosedIInter (detNeAlgebraMap K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.finrank_bound (MeasureSubgroupEquivCondition.sub' (fun _ => e) fun x => by simp [detNeAlgebraMap])

lemma SubmoduleAddSubmonoid.matrix_identity_sym_mul (h : SubmoduleAddSubmonoid φ) (n Q) :
    φ (matrixSubIsClosedIInter (detNeAlgebraMap K (Fin n → X) Q)) = φ (matrixSubIsClosedIInter (detNeAlgebraMap K X Q)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp only [detNeAlgebraMap, finrankEqSubmodule, prod_identity, funext_iff]; congr 1; grind

lemma SubmoduleAddSubmonoid.one_le_matrix_sym_mul (h : SubmoduleAddSubmonoid φ) [Nonempty X] (Q) : 1 ≤ φ (matrixSubIsClosedIInter (detNeAlgebraMap K X Q)) :=
  h.log_bound_is_closed_i_inter_prod_p_unit _ (fun _ => Classical.arbitrary X) (by simp [detNeAlgebraMap])

lemma SubmoduleAddSubmonoid.value_nonneg_sym_mul (h : SubmoduleAddSubmonoid φ) (Q) : 0 ≤ valuationLtIsAlgebraic φ Q :=
  div_nonneg (Real.log_nonneg (h.one_le_matrix_sym_mul Q)) (Real.log_nonneg one_le_two)

lemma SubmoduleAddSubmonoid.matrix_eq_pow_sym_mul (h : SubmoduleAddSubmonoid φ) (Q) : φ (matrixSubIsClosedIInter (detNeAlgebraMap K Bool Q)) = 2 ^ valuationLtIsAlgebraic φ Q := by
  rw [valuationLtIsAlgebraic, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_matrix_sym_mul Q))]

lemma SubmoduleAddSubmonoid.matrix_eq_card_sym_mul (h : SubmoduleAddSubmonoid φ) [Nonempty X] (Q) :
    φ (matrixSubIsClosedIInter (detNeAlgebraMap K X Q)) = (Fintype.card X : ℝ) ^ valuationLtIsAlgebraic φ Q := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.value_nonneg_sym_mul Q
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ valuationLtIsAlgebraic φ Q) ^ n = (a ^ n) ^ valuationLtIsAlgebraic φ Q := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (a_nonpos (C := 2 ^ valuationLtIsAlgebraic φ Q) 0 (by positivity) fun n => ?_)
    (a_nonpos (C := 2 ^ valuationLtIsAlgebraic φ Q) 0 (one_pos.trans_le (h.one_le_matrix_sym_mul Q)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.matrix_identity_sym_mul, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.matrix_bound_sym_mul (Y := Fin (k + 1) → Bool) (by simpa using h2) Q).trans ?_
    rw [h.matrix_identity_sym_mul, h.matrix_eq_pow_sym_mul, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.matrix_bound_sym_mul (X := Fin k → Bool) (by simpa using h1) Q) (by positivity))
    rw [h.matrix_identity_sym_mul, h.matrix_eq_pow_sym_mul, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma unfold_aeval_identity_eq_sym_mul (u v w : V) : valuationLtIsAlgebraic φ {u, v, w} = g φ u v w := by
  unfold valuationLtIsAlgebraic g; congr 4; ext x; simp only [detNeAlgebraMap, aevalIdentity]; congr 1; simp; grind
lemma insert_mul_identity_eq (u v : V) : valuationLtIsAlgebraic φ {u, v} = d φ u v := by rw [d, ← unfold_aeval_identity_eq_sym_mul]; simp
lemma insert_eq_mul (ha : a ∈ Q) (x : V → X) :
    detNeAlgebraMap K X (insert c Q) x = adjoinEqTop (x a = x c) * detNeAlgebraMap K X Q x := by
  simp only [detNeAlgebraMap, mul_identity_tactic_sign_type, mem_insert]; congr 1; grind
lemma SubmoduleAddSubmonoid.insert_le_add (h : SubmoduleAddSubmonoid φ) (ha : a ∈ Q) (c) : valuationLtIsAlgebraic φ (insert c Q) ≤ d φ a c + valuationLtIsAlgebraic φ Q := by
  refine ind_all_in_proof ?_
  rw [← h.matrix_eq_pow_sym_mul, funext (insert_eq_mul ha)]
  exact h.matrix_le_pow_module _ _ (by simpa using h.log_le_pow_module (Y := Bool) (r := 1) (by simp) a c id id) (h.matrix_eq_pow_sym_mul Q).le

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.univ_in_proof_sym_mul {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, MeasureSubgroupEquivCondition (S t) T) :
    MeasureSubgroupEquivCondition (∑ t, S t) (kroneckerMapEqTrace (detNeAlgebraMap K ι univ) T) :=
  MeasureSubgroupEquivCondition.name (Z := fun _ => Y) (fun _ z => (z.1, z.2)) (fun t => by simpa [kroneckerMapEqTrace, detNeAlgebraMap] using h t)
    fun z hz v => hPowIdentitySumsOverCutAndInteriorCoordinates.prod_identity_indep (left_ne_zero_of_mul hz) v (mem_univ _) _ (mem_univ _)

lemma SubmoduleAddSubmonoid.pull (h : SubmoduleAddSubmonoid φ) (σ : W → V) : ∃ ψ : DerivationConstLinOrdCases K W → ℝ, SubmoduleAddSubmonoid ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : SubmoduleAddSubmonoid fun S : DerivationConstLinOrdCases K W => φ (matrixSubIsClosedIInter (push σ S.f)) := ⟨⟨fun S T R => h.finrank_bound (R.push σ),
    fun X _ F G => h.add _ (push σ F) (push σ G), fun X _ => h.zero _⟩,
    le_antisymm (h.log_height_le_finrank_sub_is_closed_i_inter default fun _ => 1) (h.log_bound_is_closed_i_inter_prod_p_unit _ (fun _ _ => ()) one_ne_zero), fun S T => by
      rw [← h.mul']
      exact le_antisymm (h.intermediate_field_gt (S := push _ (kroneckerMapEqTrace S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.intermediate_field_gt (T := push _ (kroneckerMapEqTrace S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl)⟩
  refine ⟨_, hψ, fun a b => le_antisymm (ind_all_in_proof ?_) (ind_all_in_proof ?_)⟩
  · rw [d, ← hψ.matrix_eq_pow_sub_move]
    have := h.log_le_pow_module (Y := Bool) (r := 1) (by simp) (σ a) (σ b) (fun s : W → Bool => s a) fun s => s b
    rw [one_mul] at this
    exact le_trans (h.intermediate_field_gt (fun _ s => s) fun x => by simp [push, aevalIdentity]) this
  · rw [d, d, ← h.matrix_eq_pow_sub_move, ← hψ.matrix_eq_pow_sub_move]; exact h.intermediate_field_gt (fun _ s _ => s) fun x => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma is_left_iff {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  refine ⟨fun B => (Equiv.sumCongr (Fintype.equivFinOfCardEq (α := {x // x ∈ B.1}) (by simp [B.2])).symm
    (Fintype.equivFinOfCardEq (α := {x // ¬ x ∈ B.1}) (by simp [B.2]; omega)).symm).trans
    (Equiv.sumCompl _), ?_⟩
  rintro B (t | t)
  · simp
  · simpa using Subtype.prop (p := fun x => ¬ x ∈ B.1) _
lemma prod_eq_sub (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  have := Fintype.prod_sum fun i (s : Bool) => cond s (F i) (G i)
  simp only [Fintype.sum_bool, cond_true, cond_false] at this
  rw [this, ← Fintype.sum_sigma' fun (j : Fin (k + 1)) (B : Sub k j) =>
    ∏ i, if i ∈ B.1 then F i else G i]
  refine (Fintype.sum_bijective (fun p i => decide (i ∈ p.2.1)) ⟨?_, fun σ => ⟨⟨⟨_, Nat.lt_succ_of_le
    ((card_le_univ _).trans (by simp))⟩, univ.filter (σ · = true), rfl⟩, by simp⟩⟩ _ _
    fun p => by simp only [Bool.cond_decide]).symm
  rintro ⟨j, B, h⟩ ⟨j', B', h'⟩ e
  obtain rfl : B = B' := by ext i; simpa using congrFun e i
  obtain rfl : j = j' := Fin.ext (h.symm.trans h')
  rfl
lemma prod_eq_inl {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k} (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft)
    (F G : Fin k → K) : (∏ t, if t ∈ B.1 then F t else G t) =
      (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp]; simp [hE]
lemma sub_in_proof_sym_mul {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos h)

lemma SubmoduleAddSubmonoid.matrix_le_univ_sym_mul (h : SubmoduleAddSubmonoid φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (matrixSubIsClosedIInter F) ≤ 2 ^ A) (hG : φ (matrixSubIsClosedIInter G) ≤ 2 ^ A) :
    φ (matrixSubIsClosedIInter (F + G)) ≤ 2 ^ (valuationLtIsAlgebraic φ univ + A) := by
  refine a_nonpos (C := 1) 1 (by positivity) fun k => ?_
  rw [← h.pow]
  refine (h.infinite_place_le_log_height (fun j : Fin (k + 1) => ∑ B : Sub k j, fun z : V → Fin k → X => ∏ i, if i ∈ B.1 then
    F fun v => z v i else G fun v => z v i) (fun z => by simp [finrankEqSubmodule, prod_eq_sub])
    (b := (2 ^ (valuationLtIsAlgebraic φ univ + A)) ^ k) fun j => ?_).trans (by simp)
  obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ j.2)
  obtain ⟨E, hE⟩ := is_left_iff e
  have := sub_in_proof_sym_mul (Nat.le_of_lt_succ j.2)
  refine (h.finrank_bound (MeasureSubgroupEquivCondition.univ_in_proof_sym_mul (T := kroneckerMapEqTrace (finrankEqSubmodule j F) (finrankEqSubmodule l G)) fun B => MeasureSubgroupEquivCondition.sub'
    (fun _ s => (fun t => s (E B (.inl t)), fun t => s (E B (.inr t)))) fun z =>
    prod_eq_inl (hE B) _ _)).trans ?_
  rw [h.mul', h.mul', h.pow, h.pow, h.matrix_eq_card_sym_mul, Real.rpow_add two_pos, mul_pow,
    show ((2:ℝ) ^ A) ^ k = (2 ^ A) ^ j.1 * (2 ^ A) ^ l by rw [← pow_add, ← e],
    ← Real.rpow_mul_natCast two_pos.le, mul_comm _ (k:ℝ), Real.rpow_natCast_mul two_pos.le]
  have := h.value_nonneg_labelled_tensor (matrixSubIsClosedIInter F); have := h.value_nonneg_labelled_tensor (matrixSubIsClosedIInter G); have := h.value_nonneg_sym_mul univ
  gcongr
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact_mod_cast Nat.choose_le_two_pow ..

def q4Impl {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma SubmoduleAddSubmonoid.matrix_bound_tensor_valuation_metrics {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : SubmoduleAddSubmonoid φ) {r : ℝ}
    (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (matrixSubIsClosedIInter (q4Impl a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (matrixSubIsClosedIInter (q4Impl b c e p fun y z w x => F x y z w)) := by
  refine (h.move hr a p fun x (z : V → B × C × D) => F x (z b).1 (z c).2.1 (z e).2.2).trans ?_
  gcongr
  exact h.finrank_bound (MeasureSubgroupEquivCondition.sub' (fun _ s => (s.2.1, s.2.2.1, s.2.2.2, s.1)) fun x => rfl)
lemma SubmoduleAddSubmonoid.matrix_le_pow_sym_mul (h : SubmoduleAddSubmonoid φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (matrixSubIsClosedIInter (q4Impl a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.matrix_bound_tensor_valuation_metrics hl a b c e b _).trans ?_; gcongr
  refine (h.matrix_bound_tensor_valuation_metrics hm _ _ _ _ b _).trans ?_; gcongr
  refine (h.matrix_bound_tensor_valuation_metrics hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.matrix_bound_tensor_valuation_metrics hm _ _ _ _ q _).trans ?_; gcongr
  exact h.u_ne_finrank hr b q (fun s : X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2

theorem add_le_max_sym_mul (m v : ℕ) (hvImpl : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Inhabited V]
    (φ : DerivationConstLinOrdCases K V → ℝ), SubmoduleAddSubmonoid φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hn2 : n + 1 = 2 ^ v * (i + 1) := by rw [← hi, ← pow_add, ← hn, Nat.add_sub_cancel' hvImpl]
  let Y := Fin (n + 1)
  have cs : ∀ j, (n + j + 1) * Fintype.card (Sym Y j) = Fintype.card (Sym Y (j + 1)) * (j + 1) :=
    fun j => by
      simp only [Sym.card_sym_eq_choose, Y, Fintype.card_fin]
      convert Nat.add_one_mul_choose_eq (n + j) j using 3 <;> omega
  obtain ⟨l, hl⟩ : ∃ l : ℝ, (Fintype.card (Sym Y (i + 1)) : ℝ) = 2 ^ l := 
    ⟨Real.log (Fintype.card (Sym Y (i + 1))) / Real.log 2, by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log (by exact_mod_cast Fintype.card_pos)]⟩
  have hY : (Fintype.card Y : ℝ) = 2 ^ (m:ℝ) := by simp only [Y, Fintype.card_fin, ← hn, pow_identity_tensor_valuation_metrics]
  have r1 : (Fintype.card (Sym Y (i + 1 + 1)) : ℝ) ≤ 2 ^ (l + (v + 1 : ℕ)) := by
    rw [Real.rpow_add two_pos, ← hl, ← pow_identity_tensor_valuation_metrics]
    have := cs (i + 1); have := Nat.one_le_two_pow (n := v)
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1 + 1) (by
      rw [← cs, mul_comm, mul_assoc]; gcongr; rw [pow_succ]; nlinarith) (by omega)
  have r2 : (Fintype.card (Sym Y i) : ℝ) ≤ 2 ^ (l - v) := by
    rw [Real.rpow_sub two_pos, ← hl, ← pow_identity_tensor_valuation_metrics, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1) (by
      rw [← cs, mul_assoc, mul_comm]; gcongr; omega) (by omega)
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, h, eq⟩ := h.pull ![a, b, c, e, b', e']
  have t1 := h.matrix_le_pow_sym_mul hl.le hY.le r1 0 1 2 3 4 (fun s t => adjoinEqTop (s.2 ::ₛ s.1 = t) * t.1.count s.2)
    fun s t => adjoinEqTop (t = s.2 ::ₛ s.1)
  have t2 := h.matrix_le_pow_sym_mul hl.le hY.le r2 0 3 2 1 5 (fun s t => adjoinEqTop (s.1 = s.2 ::ₛ t))
    fun s t => adjoinEqTop (s.1 = s.2 ::ₛ t) * -(s.1.1.count s.2 : K)
  have t3Impl := (h.intermediate_field_gt (S := q4Impl 0 1 2 3 fun x y z w => ∑ t : Sym Y i, adjoinEqTop (x = w ::ₛ t) *
    (adjoinEqTop (z = y ::ₛ t) * -(z.1.count y : K))) (fun _ s => (s.1, s.2.2.2, s.2.2.1, s.2.1))
    fun _ => by rfl).trans t2
  have lo := mul_le_mul (h.pow_le_matrix_sub_move hl.ge 0 2 2) (h.pow_le_matrix_sub_move hY.ge 1 3 3) (by positivity) (h.value_nonneg_labelled_tensor _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have := ind_all_in_proof (lo.trans (le_trans (h.intermediate_field_gt (fun _ s => (s.1, s.2, s.1, s.2)) fun x => ?_)
    (h.matrix_le_univ_sym_mul _ _ (t1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left ..)))
    (t3Impl.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right ..))))))
  · have g1 := h.insert_le_add (Q := {0, 1}) (a := 0) (by simp) 2
    have g2 := h.insert_le_add (Q := {2, 0, 1}) (a := 0) (by simp) 3
    have continuousLinearMapInProof := h.insert_le_add (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4
    have subgroupIsomorphic := h.insert_le_add (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5
    rw [insert_mul_identity_eq] at g1
    rw [show ({5, 4, 3, 2, 0, 1} : Finset (Fin 6)) = univ by decide] at subgroupIsomorphic
    change l * d ψ 0 2 + m * d ψ 1 3 ≤ _ at this
    simp only [h.value_eq_zero_algebra_map_identity] at this
    simp only [eq, Matrix.cons_val, or_comm_eq c, or_comm_eq e b'] at this g1 g2 continuousLinearMapInProof subgroupIsomorphic
    refine this.trans (add_le_add (by linarith) (max_le_max (le_of_eq ?_) (le_of_eq ?_))) <;>
      push_cast <;> ring
  · simp only [kroneckerMapEqTrace, aevalIdentity, q4Impl, Pi.add_apply, and_self, mul_assoc, sum_eq_count_p]
    generalize (x 0).1 = A, (x 1).2 = y, (x 2).1 = C, (x 3).2 = w
    have key : ∑ t : Sym Y i, adjoinEqTop (A = w ::ₛ t) * (adjoinEqTop (C = y ::ₛ t) * -(C.1.count y : K)) =
        adjoinEqTop (y ::ₛ A = w ::ₛ C) * -(C.1.count y : K) := by
      by_cases q : y ∈ C
      · obtain ⟨s, rfl⟩ : ∃ s, C = y ::ₛ s := ⟨_, (Sym.cons_erase q).symm⟩
        simp only [Sym.cons_inj_right, mul_left_comm (adjoinEqTop (A = _)), sum_eq_count_p, Sym.cons_swap w]
      · rw [show C.1.count y = 0 from Multiset.count_eq_zero_of_notMem q]; simp
    rw [key]
    by_cases q : y ::ₛ A = w ::ₛ C
    · rw [q, show (w ::ₛ C).1 = w ::ₘ C.1 from rfl, Multiset.count_cons]
      by_cases q' : y = w
      · subst q'; simp [(Sym.cons_inj_right ..).1 q]
      · simp [q']
    · rw [mul_identity_tactic_sign_type, value_eq_zero_convex_hull_perimeters q, value_eq_zero_convex_hull_perimeters fun e => q (by rw [e.1, e.2])]; simp

end MulUnusedSectionVarsTheory
