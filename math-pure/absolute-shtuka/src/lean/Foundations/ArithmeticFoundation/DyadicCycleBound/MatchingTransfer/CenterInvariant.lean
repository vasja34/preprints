-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.ArithmeticAction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace SubmoduleMatrixArithmeticAction
variable (C : SubmoduleMatrixArithmeticAction π)
def fderivIdentityInl (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev InlCondition := {p : J × Bool // ¬ C.ToPArithmeticAction p.2 p.1}
lemma iff_ext_iff_conj_identity (p : J × Bool) : C.fderivIdentityInl p = p ↔ C.σ p.2 p.1 = p.1 := by simp [fderivIdentityInl, Prod.ext_iff]
lemma p_identity_center_invariant (p : J × Bool) : C.fderivIdentityInl (C.fderivIdentityInl p) = p := by simp [fderivIdentityInl, C.inv]
lemma conj_identity (p : J × Bool) : C.fderivIdentityInl (C.fderivIdentityInl p) = p ∧ (C.fderivIdentityInl p = p → ¬ C.ToPArithmeticAction p.2 p.1) ∧
    (C.fderivIdentityInl p ≠ p → (¬ C.ToPArithmeticAction (C.fderivIdentityInl p).2 (C.fderivIdentityInl p).1 ↔ ¬ ¬ C.ToPArithmeticAction p.2 p.1)) :=
  ⟨C.p_identity_center_invariant p, fun h t => C.y_distinct t ((C.iff_ext_iff_conj_identity p).1 h), fun h => not_congr (C.iff_aeval_iff_y_distinct (mt (C.iff_ext_iff_conj_identity p).2 h))⟩
def rep (p : J × Bool) : C.InlCondition :=
  if h : C.ToPArithmeticAction p.2 p.1 then ⟨C.fderivIdentityInl p, fun t => (C.iff_aeval_iff_y_distinct (C.y_distinct h)).1 t h⟩ else ⟨p, h⟩
lemma rep_eq_r (r : C.InlCondition) : C.rep r.1 = r := dif_neg r.2
lemma rep_identity_matching_transfer (p : J × Bool) : C.rep (C.fderivIdentityInl p) = C.rep p := by
  have := C.conj_identity p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma rep_identity_center_invariant (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.fderivIdentityInl p := by
  unfold rep; split_ifs <;> simp

lemma icc_eq_range {V : Type} [Fintype V] (G : (J × Bool → V) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ m : J × Bool → V, adjoinEqTop (∀ p, m p = m (C.fderivIdentityInl p)) * G m = ∑ μ : C.InlCondition → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.InlCondition → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.rep_eq_r] using congrFun e r
  · refine mul_eq_zero_of_left (value_eq_zero_convex_hull_perimeters fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.rep_identity_center_invariant p with t | t <;> simp only [t, ← e]
  · rw [one_identity_equivalence_loc fun p => by simp only [C.rep_identity_matching_transfer], one_mul]
end SubmoduleMatrixArithmeticAction

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (SubmoduleExistsNumberFieldMvPolynomial R w ⊕ Bool × L → F) → SubmoduleAddMonoidAlgebraFrame) (c : J → Option (Bool × Fin τ) → F)

def inlGt (x : J × Bool × L → F) (y : (J × SubmoduleMatchingTransfer R) × BtImpl R τ w → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∏ j, argDeduction e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def matrixBool (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def SubmoduleMatrixArithmeticAction.idealInProof (C : SubmoduleMatrixArithmeticAction π) (m : J × Bool → SubmoduleExistsNumberFieldMvPolynomial R w → F) : (J × SubmoduleMatchingTransfer R) × BtImpl R τ w → F :=
  cardLeN e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def SubmoduleMatrixArithmeticAction.mvPolynomialEqAeval (C : SubmoduleMatrixArithmeticAction π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : SubmoduleExistsNumberFieldMvPolynomial R w → F) : SubmoduleAddMonoidAlgebraFrame :=
  if C.fderivIdentityInl r = r then adjoinEqTop (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.fderivIdentityInl r) r)))

def ElimConditionCenterInvariant : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma inr_eq_zero_center_invariant (h2 : ElimConditionCenterInvariant A) {g g' m x} (h : existsNumberFieldMvPolynomial A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [existsNumberFieldMvPolynomial, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (a_identity_sparse_compaction _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (prod_identity_indep h).1 (.inr (j, i))]

lemma submodule_condition_iff (hk : card J ≤ 2 ^ k) (h : NameSpanChartKindData c π) (C : SubmoduleMatrixArithmeticAction π) (y : (J × SubmoduleMatchingTransfer R) × BtImpl R τ w → F)
    (m : J → Bool × SubmoduleExistsNumberFieldMvPolynomial R w → F) : (∀ j, SubmoduleConditionSlotsIdle e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = cardLeN e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.cond_identity hk _ _)] using (C.lab C.a).2 rfl (π⁻¹ j)
  · simp [SubmoduleMatrixArithmeticAction.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem center_invariant (hk : card J ≤ 2 ^ k) (h2 : ElimConditionCenterInvariant A) (h : NameSpanChartKindData c π) (C : SubmoduleMatrixArithmeticAction π) (x y) :
    inlGt e₁ e₂ e₃ A c x y * prImpl y = ∑ v, ∑ m : J × Bool → SubmoduleExistsNumberFieldMvPolynomial R w → F, adjoinEqTop (∀ p, m p = m (C.fderivIdentityInl p)) *
      (adjoinEqTop (y = C.idealInProof e₁ e₂ e₃ c m) *
        ∏ p, existsNumberFieldMvPolynomial A (adjoinEqTop (C.ToPArithmeticAction p.2 p.1)) (adjoinEqTop (C.ToPArithmeticAction p.2 (C.σ p.2 p.1))) (m p) (matrixBool x v p)) := by
  simp only [inlGt, argDeduction, ← sum_identity_cond_false, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_identity_tactic_sign_type]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, existsIdealMvPolynomial, prod_mul_distrib, prod_identity] at n
    have ok := prod_identity_indep n.1.1
    obtain rfl : y = cardLeN e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact u_identity_arithmetic_action e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (sum_equiv_equiv_gt _).trans (sum_congr rfl fun m _ => ?_)
  simp only [existsIdealMvPolynomial, prod_mul_distrib, prod_identity, Sum.elim_inl, Sum.elim_inr, submodule_condition_iff e₁ e₂ e₃ hk h C, C.cond_identity_arithmetic_action hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change prImpl y * (adjoinEqTop (y = C.idealInProof e₁ e₂ e₃ c m) * ∏ j, ∏ s, existsNumberFieldMvPolynomial A _ _ (m (j, s)) (matrixBool x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := prod_identity_indep (left_ne_zero_of_mul z)
  refine (inl_identity_rec_eq e₁ e₂ e₃ hk h C _ fun s y j i t => inr_eq_zero_center_invariant h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (propext_exacts_eq ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma rep_eq_inl_condition (C : SubmoduleMatrixArithmeticAction π) (μ : C.InlCondition → SubmoduleExistsNumberFieldMvPolynomial R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, existsNumberFieldMvPolynomial A (adjoinEqTop (C.ToPArithmeticAction p.2 p.1)) (adjoinEqTop (C.ToPArithmeticAction p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.InlCondition, C.mvPolynomialEqAeval A X r (μ r) := by
  rw [prod_pair C.conj_identity]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_identity_matching_transfer, C.rep_eq_r, SubmoduleMatrixArithmeticAction.mvPolynomialEqAeval]
  by_cases n : C.fderivIdentityInl r = r
  · simp [existsNumberFieldMvPolynomial, n, (C.iff_ext_iff_conj_identity _).1 n, r.2, funext_iff (α := L)]
  · have := (C.iff_aeval_iff_y_distinct (mt (C.iff_ext_iff_conj_identity _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [existsNumberFieldMvPolynomial, SubmoduleMatrixArithmeticAction.fderivIdentityInl, r.2, this, mul_comm]

theorem ideal_gt_rep (hk : card J ≤ 2 ^ k) (h2 : ElimConditionCenterInvariant A) (h : NameSpanChartKindData c π) (C : SubmoduleMatrixArithmeticAction π) (x)
    (G : ((J × SubmoduleMatchingTransfer R) × BtImpl R τ w → F) → SubmoduleAddMonoidAlgebraFrame) : ∑ y, G y * (inlGt e₁ e₂ e₃ A c x y * prImpl y) =
      ∑ v, ∑ μ : C.InlCondition → SubmoduleExistsNumberFieldMvPolynomial R w → F, G (C.idealInProof e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.InlCondition, C.mvPolynomialEqAeval A (matrixBool x v) r (μ r) := by
  simp only [center_invariant e₁ e₂ e₃ hk h2 h C, C.icc_eq_range, rep_eq_inl_condition, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sum_identity_bool]

lemma ideal_identity_center_invariant (hk : card J ≤ 2 ^ k) (h2 : ElimConditionCenterInvariant A) (h : NameSpanChartKindData c π) (C : SubmoduleMatrixArithmeticAction π) {x y}
    (n : inlGt e₁ e₂ e₃ A c x y * prImpl y ≠ 0) :
    ∃ m : J × Bool → SubmoduleExistsNumberFieldMvPolynomial R w → F, (∀ p, m p = m (C.fderivIdentityInl p)) ∧ y = C.idealInProof e₁ e₂ e₃ c m := by
  rw [center_invariant e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, prod_identity_indep (left_ne_zero_of_mul n), prod_identity_indep (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma submodule_eq_matrix_center_invariant (C : SubmoduleMatrixArithmeticAction π) (x : J × Bool × L → F) :
    (adjoinEqTop (∀ y i, x (y, false, i) = x (π y, true, i)) : SubmoduleAddMonoidAlgebraFrame) =
      ∑ v, adjoinEqTop (∀ p i, matrixBool x v p (false, i) = matrixBool x v (C.fderivIdentityInl p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, matrixBool, SubmoduleMatrixArithmeticAction.fderivIdentityInl, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sum_identity_unit (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
