-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.SubIsClosedIInter
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset Filter


lemma a_nonpos {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra hc
  have hr : 1 < x / y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx : 0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : DerivationConstLinOrdCases K V → ℝ}

noncomputable def aevalIdentity (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  adjoinEqTop (x u = x v ∧ x u = x w)

noncomputable def g (φ : DerivationConstLinOrdCases K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (matrixSubIsClosedIInter (aevalIdentity K Bool u v w))) / Real.log 2
noncomputable def d (φ : DerivationConstLinOrdCases K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma SubmoduleAddSubmonoid.matrix_bound_sub_move (h : SubmoduleAddSubmonoid φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (matrixSubIsClosedIInter (aevalIdentity K X u v w)) ≤ φ (matrixSubIsClosedIInter (aevalIdentity K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.finrank_bound (MeasureSubgroupEquivCondition.sub' (fun _ => e) fun x => by simp [aevalIdentity])

lemma SubmoduleAddSubmonoid.matrix_identity_sub_move (h : SubmoduleAddSubmonoid φ) (n u v w) :
    φ (matrixSubIsClosedIInter (aevalIdentity K (Fin n → X) u v w)) = φ (matrixSubIsClosedIInter (aevalIdentity K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [aevalIdentity, finrankEqSubmodule, prod_identity, funext_iff, forall_and]

lemma SubmoduleAddSubmonoid.one_le_matrix_sub_move (h : SubmoduleAddSubmonoid φ) [Nonempty X] (u v w) : 1 ≤ φ (matrixSubIsClosedIInter (aevalIdentity K X u v w)) :=
  h.log_bound_is_closed_i_inter_prod_p_unit _ (fun _ => Classical.arbitrary X) (by simp [aevalIdentity])

lemma SubmoduleAddSubmonoid.value_nonneg_label_space_geometry (h : SubmoduleAddSubmonoid φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_matrix_sub_move u v w)) (Real.log_nonneg one_le_two)
lemma SubmoduleAddSubmonoid.value_nonneg_comap_submodule (h : SubmoduleAddSubmonoid φ) (u v) : 0 ≤ d φ u v := h.value_nonneg_label_space_geometry ..

lemma SubmoduleAddSubmonoid.matrix_eq_pow_sub_move (h : SubmoduleAddSubmonoid φ) (u v w) : φ (matrixSubIsClosedIInter (aevalIdentity K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_matrix_sub_move u v w))]

lemma SubmoduleAddSubmonoid.aeval_identity_inl_sub_move (h : SubmoduleAddSubmonoid φ) [Nonempty X] (u v w) :
    φ (matrixSubIsClosedIInter (aevalIdentity K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.value_nonneg_label_space_geometry u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (a_nonpos (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (a_nonpos (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.one_le_matrix_sub_move u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.matrix_identity_sub_move, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.matrix_bound_sub_move (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.matrix_identity_sub_move, h.matrix_eq_pow_sub_move, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.matrix_bound_sub_move (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.matrix_identity_sub_move, h.matrix_eq_pow_sub_move, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma SubmoduleAddSubmonoid.matrix_le_pow_sub_move (h : SubmoduleAddSubmonoid φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (matrixSubIsClosedIInter (aevalIdentity K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (aevalIdentity K X u v w) 0, h.zero]; positivity
  · rw [h.aeval_identity_inl_sub_move, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.value_nonneg_label_space_geometry ..)

lemma SubmoduleAddSubmonoid.pow_le_matrix_sub_move (h : SubmoduleAddSubmonoid φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (matrixSubIsClosedIInter (aevalIdentity K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.aeval_identity_inl_sub_move, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.value_nonneg_label_space_geometry ..)

lemma ind_all_in_proof {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma MeasureSubgroupEquivCondition.move (u v : V) (G : X → (V → Y) → K) : MeasureSubgroupEquivCondition (comapIdentityProdConstOneEmpty u G) (kroneckerMapEqTrace (aevalIdentity K X u v v) (comapIdentityProdConstOneEmpty v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact MeasureSubgroupEquivCondition.sub' (fun _ s => (s.1, s)) fun x => by simp [kroneckerMapEqTrace, aevalIdentity]
  · refine MeasureSubgroupEquivCondition.trans (T := comapIdentityProdConstOneEmpty v fun (t : X) (z : V → X × Y) =>
      adjoinEqTop ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact MeasureSubgroupEquivCondition.comap_identity_sub_is_closed_i_inter v (fun _ _ => (1:K)) fun z => by simp [comapIdentityProdConstOneEmpty]
    · exact MeasureSubgroupEquivCondition.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [kroneckerMapEqTrace, aevalIdentity, comapIdentityProdConstOneEmpty, huv]

lemma SubmoduleAddSubmonoid.move (h : SubmoduleAddSubmonoid φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (matrixSubIsClosedIInter (comapIdentityProdConstOneEmpty u G)) ≤ 2 ^ (r * d φ u v) * φ (matrixSubIsClosedIInter (comapIdentityProdConstOneEmpty v G)) := by
  refine (h.finrank_bound (MeasureSubgroupEquivCondition.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.matrix_le_pow_sub_move hr ..) (h.value_nonneg_labelled_tensor _)

lemma or_comm_eq (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [aevalIdentity]; congr 1; grind

lemma SubmoduleAddSubmonoid.value_eq_zero_algebra_map_identity (h : SubmoduleAddSubmonoid φ) (u) : d φ u u = 0 := by
  refine le_antisymm (ind_all_in_proof ?_) (h.value_nonneg_comap_submodule ..)
  rw [d, ← h.matrix_eq_pow_sub_move, Real.rpow_zero]
  convert h.log_height_le_finrank_sub_is_closed_i_inter u fun _ : Bool => (1:K) using 3; ext; simp [aevalIdentity]

lemma SubmoduleAddSubmonoid.one_bound_sub_move (h : SubmoduleAddSubmonoid φ) (u v) : d φ u v ≤ 1 := by
  refine ind_all_in_proof ?_
  rw [d, ← h.matrix_eq_pow_sub_move, Real.rpow_one]
  refine (h.infinite_place_le_log_height (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [aevalIdentity]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.log_height_le_finrank_sub_is_closed_i_inter v fun s => if s = b then 1 else 0)
    exact h.finrank_bound (MeasureSubgroupEquivCondition.det_log u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)

lemma SubmoduleAddSubmonoid.tri_impl (h : SubmoduleAddSubmonoid φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine ind_all_in_proof ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => adjoinEqTop (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.matrix_eq_pow_sub_move u w, ← h.matrix_eq_pow_sub_move v w]
  refine (h.finrank_bound (MeasureSubgroupEquivCondition.sub' (fun _ s => (s, s)) fun x => by simp [aevalIdentity, comapIdentityProdConstOneEmpty])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases hvImpl : v = w
  · subst hvImpl
    exact (h.log_height_le_finrank_sub_is_closed_i_inter v fun s : Bool × Bool => adjoinEqTop (s.1 = s.2)).trans (h.one_le_matrix_sub_move ..)
  · exact h.finrank_bound (MeasureSubgroupEquivCondition.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [aevalIdentity, comapIdentityProdConstOneEmpty, hvImpl])

lemma SubmoduleAddSubmonoid.u_ne_finrank (h : SubmoduleAddSubmonoid φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (matrixSubIsClosedIInter fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.finrank_bound (MeasureSubgroupEquivCondition.sum_gt_protected_sub p a fun i z => b (z q) i)).trans 
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.log_height_le_finrank_sub_is_closed_i_inter q fun s : X × Y => b s.2 s.1)

end MulUnusedSectionVarsTheory
