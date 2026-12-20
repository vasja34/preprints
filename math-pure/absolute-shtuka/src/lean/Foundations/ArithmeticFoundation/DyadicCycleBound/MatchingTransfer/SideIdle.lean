-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.MaskCond

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : AddMonoidAlgebraData}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w ⊕ Bool × L → F) → SubmoduleAddMonoidAlgebraFrame} {c : J → Option (Bool × Fin τ) → F}

def SubmoduleMatrixArithmeticAction.MatrixSideIdle (C : SubmoduleMatrixArithmeticAction π) (α : J × SubmoduleMatchingTransfer (Bool ⊕ R) → F) (r : J × Bool) (μ : SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R), adjoinEqTop (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def SubmoduleMatrixArithmeticAction.submoduleSideIdle (C : SubmoduleMatrixArithmeticAction π) (A : Bool → (SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w ⊕ Bool × L → F) → SubmoduleAddMonoidAlgebraFrame) (α : J × SubmoduleMatchingTransfer (Bool ⊕ R) → F)
    (X : J × Bool → Bool × L → F) (r : J × Bool) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ μ, (adjoinEqTop (C.MatrixSideIdle α r μ) * if C.fderivIdentityInl r = r then 1 else adjoinEqTop (C.MatrixSideIdle α (C.fderivIdentityInl r) μ)) * C.mvPolynomialEqAeval A X r μ
def dimInProof (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × SubmoduleMatchingTransfer (Bool ⊕ R) → F) (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) - wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma inl_identity_side_idle (hk : card J ≤ 2 ^ k) (h2 : ElimConditionCenterInvariant A) (h : NameSpanChartKindData c π) (C : SubmoduleMatrixArithmeticAction π) (α : J × SubmoduleMatchingTransfer (Bool ⊕ R) → F) (x) :
    ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (inlGt e₁ e₂ e₃ A c x y * prImpl y) =
      adjoinEqTop (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.InlCondition, C.submoduleSideIdle A α (matrixBool x v) r := by
  rw [ideal_gt_rep e₁ e₂ e₃ hk h2 h C, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [SubmoduleMatrixArithmeticAction.submoduleSideIdle, ← sum_identity_cond_false, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split : (∀ j, C.idealInProof e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b, c j none = α (j, .inl b)) ∧ ∀ p, C.MatrixSideIdle α p (μ (C.rep p)) := by
    simp only [Prod.forall, Sum.forall, forall_and, SubmoduleMatrixArithmeticAction.idealInProof, inl_identity_arithmetic_action, inr_eq_elim e₁ e₂ e₃ hk, SubmoduleMatrixArithmeticAction.MatrixSideIdle]
  rw [propext_exacts_eq split, submodule_eq_mul, ← prod_identity fun p => C.MatrixSideIdle α p (μ (C.rep p)), prod_pair C.conj_identity]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.rep_identity_matching_transfer, C.rep_eq_r]; congr)

lemma cond_eq_one (h : NameSpanChartKindData c π) (C : SubmoduleMatrixArithmeticAction π) {r : J × Bool} (n : C.fderivIdentityInl r ≠ r) (b : Bool) :
    c (cond b (C.fderivIdentityInl r) r).1 none = 1 := by
  refine by_contra fun t => n ((C.iff_ext_iff_conj_identity r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t), (C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × SubmoduleMatchingTransfer (Bool ⊕ R) → F} {r : J × Bool}

lemma cut_out_in_weight_gt_submodule_side_idle (C : SubmoduleMatrixArithmeticAction π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t) (h1 : ∀ q, sd (vr (C.fderivIdentityInl r) q) = t) :
    CutOutInWeightImpl sd 0 fun z => C.submoduleSideIdle A α (fun p q => z (vr p q)) r := by
  refine .det_log t fun z z' e => ?_
  have : ∀ b q, z (vr (cond b (C.fderivIdentityInl r) r) q) = z' (vr (cond b (C.fderivIdentityInl r) r) q) := by
    rintro (_ | _) q; exacts [e _ (h0 q), e _ (h1 q)]
  simp only [SubmoduleMatrixArithmeticAction.submoduleSideIdle, SubmoduleMatrixArithmeticAction.mvPolynomialEqAeval, this, fun q => e _ (h0 q)]

lemma cut_out_in_weight_gt_submodule_fderiv_identity_inl (hValuePosSideIdle : 0 ≤ γ) (C : SubmoduleMatrixArithmeticAction π) (n : C.fderivIdentityInl r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutOutInWeightImpl sd (dimInProof c (card L) w γ α r) fun z => C.submoduleSideIdle A α (fun p q => z (vr p q)) r := by
  have n' := (C.iff_ext_iff_conj_identity r).1 n
  by_cases t : ∀ o, 0 = α (r.1, .inr (r.2, o))
  swap
  · exact CutOutInWeightImpl.aeval_iff.congr fun z => by simp [SubmoduleMatrixArithmeticAction.submoduleSideIdle, SubmoduleMatrixArithmeticAction.MatrixSideIdle, n', t]
  refine ((CutOutInWeightImpl.inl_mem_inr fun i => CutOutInWeightImpl.cut_out_in_weight_gt (vr r (false, i)) (vr r (true, i))).mono ?_).congr fun z => ?_
  · by_cases u : c r.1 none = 1 <;> simp [dimInProof, h0, ← t, wt, u]
  · simp [SubmoduleMatrixArithmeticAction.submoduleSideIdle, SubmoduleMatrixArithmeticAction.MatrixSideIdle, SubmoduleMatrixArithmeticAction.mvPolynomialEqAeval, n, n', ← t, submodule_eq_mul, prod_identity]

lemma cut_out_in_weight_gt_submodule_matching_transfer (h : SubmoduleMaskElimMaskData D i p γ A) (hc : NameSpanChartKindData c π) (C : SubmoduleMatrixArithmeticAction π) (n : C.fderivIdentityInl r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.fderivIdentityInl r) r) q) = q.1) :
    CutOutInWeightImpl sd (dimInProof c (card L) w γ α r + dimInProof c (card L) w γ α (C.fderivIdentityInl r))
      fun z => C.submoduleSideIdle A α (fun p q => z (vr p q)) r := by
  have n0 : C.σ r.2 r.1 ≠ r.1 := mt (C.iff_ext_iff_conj_identity r).2 n
  have n1 : C.σ (C.fderivIdentityInl r).2 (C.fderivIdentityInl r).1 ≠ (C.fderivIdentityInl r).1 := mt (C.iff_ext_iff_conj_identity _).2 (by rw [C.p_identity_center_invariant]; exact n.symm)
  let a : Bool ⊕ R → F := fun j => α (r.1, .inr (r.2, some j))
  by_cases t : (∀ o : Option _, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
    ∀ o : Option _, α ((C.fderivIdentityInl r).1, .inr ((C.fderivIdentityInl r).2, o)) = o.elim 1 a
  swap
  · refine CutOutInWeightImpl.aeval_iff.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [if_neg n, mul_identity_tactic_sign_type] at e
    obtain ⟨a0, a1⟩ := prod_identity_indep e
    simp only [SubmoduleMatrixArithmeticAction.MatrixSideIdle, one_identity_equivalence_loc n0, one_identity_equivalence_loc n1, one_mul] at a0 a1
    simp only [a, ← a0, ← a1, Option.elim_some, implies_true, and_self]
  have am : ∀ μ : SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w → F, C.MatrixSideIdle α r μ ∧ C.MatrixSideIdle α (C.fderivIdentityInl r) μ ↔ (fun j => μ (.inl j)) = a := fun μ => by
    simp only [SubmoduleMatrixArithmeticAction.MatrixSideIdle, one_identity_equivalence_loc n0, one_identity_equivalence_loc n1, one_mul, t.1, t.2, and_self, Option.forall, Option.elim, true_and,
      funext_iff]
  refine (((h.cut a).support_eq_algebra_map (fun q => vr (cond q.1 (C.fderivIdentityInl r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0 := cond_eq_one hc C n false
    have u1 := cond_eq_one hc C n true
    have wo : wt (fun o : Option _ => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]; rfl
    simp only [Bool.cond_true, Bool.cond_false] at u0 u1
    simp only [dimInProof, u0, u1, t.1, t.2, wo, ite_true, Option.elim_some, hvImpl]
    push_cast; ring
  · simp only [SubmoduleMatrixArithmeticAction.submoduleSideIdle, SubmoduleMatrixArithmeticAction.mvPolynomialEqAeval, if_neg n, mul_identity_tactic_sign_type, am, inl_eq_sum (U := Bool ⊕ R), Sum.elim_inl, ← mul_sum, sum_identity_bool]
end

lemma cut_out_in_weight_gt_inl_condition (hk : card J ≤ 2 ^ k) (hValuePosSideIdle : 0 ≤ γ) (h : SubmoduleMaskElimMaskData D i p γ A) (hc : NameSpanChartKindData c π) (C : SubmoduleMatrixArithmeticAction π)
    (α : J × SubmoduleMatchingTransfer (Bool ⊕ R) → F) (s : Bool) :
    CutOutInWeightImpl (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j, dimInProof c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.InlCondition, C.submoduleSideIdle A α (matrixBool x v) r := by
  let sd := Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q : J × L => decide (c q.1 none = 1) && !s
  let vr := fun (p : J × Bool) (q : Bool × L) =>
    (if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) : J × Bool × L ⊕ J × L)
  let cs := fun p : J × Bool => if p.2 = s then dimInProof c (card L) w γ α p else 0
  have side : ∀ p q, sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, _ | _⟩ ⟨_ | _, i⟩ <;> cases s <;> simp [sd, vr]
  have powNeZero : ∀ r : C.InlCondition, CutOutInWeightImpl sd (cs r + if C.fderivIdentityInl r = r then 0 else cs (C.fderivIdentityInl r))
      fun z => C.submoduleSideIdle A α (fun p q => z (vr p q)) r := fun ⟨r, _⟩ => by
    have prodEqMul : (C.fderivIdentityInl r).2 = r.2 := rfl
    by_cases e : r.2 = s <;> by_cases n : C.fderivIdentityInl r = r <;> simp only [cs, prodEqMul, e, n, ite_true, ite_false, add_zero]
    · exact cut_out_in_weight_gt_submodule_fderiv_identity_inl hValuePosSideIdle C n fun q => by simp [side, e]
    · refine cut_out_in_weight_gt_submodule_matching_transfer h hc C n fun b q => ?_
      rw [side, cond_eq_one hc C n b]; cases b <;> simp [prodEqMul, e]
    · exact cut_out_in_weight_gt_submodule_side_idle C (t := decide (c r.1 none = 1) && r.2) (fun q => by simp [side, e]) fun q => by simp [side, e, n]
    · have u0 := cond_eq_one hc C n false
      have u1 := cond_eq_one hc C n true
      simp only [Bool.cond_true, Bool.cond_false] at u0 u1
      exact cut_out_in_weight_gt_submodule_side_idle C (t := r.2) (fun q => by simp [side, e, u0]) fun q => by simp [side, e, u1, prodEqMul]
  refine ((CutOutInWeightImpl.mpr_in_proof _ (CutOutInWeightImpl.inl_mem_inr powNeZero)).mono (le_of_eq ?_)).congr fun x => ?_
  · have : ∑ p, cs p = ∑ j, dimInProof c (card L) w γ α (j, s) := by simp [cs, Fintype.sum_prod_type]
    rw [← this, sum_pair C.conj_identity cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr, apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr]
    rfl

theorem cut_out_in_weight_gt_inl (hk : card J ≤ 2 ^ k) (hValuePosSideIdle : 0 ≤ γ) (h : SubmoduleMaskElimMaskData D i p γ A) (hc : NameSpanChartKindData c π)
    (α : J × SubmoduleMatchingTransfer (Bool ⊕ R) → F) :
    CutOutInWeightImpl (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (inlGt e₁ e₂ e₃ A c x y * prImpl y) := by
  obtain ⟨C⟩ := submodule_matrix_arithmetic_action π
  by_cases q : ∀ j b, c j none = α (j, .inl b)
  swap
  · exact CutOutInWeightImpl.aeval_iff.congr fun x => by rw [inl_identity_side_idle e₁ e₂ e₃ hk h.mask hc C, value_eq_zero_convex_hull_perimeters q, zero_mul]
  have total : ∑ j, dimInProof c (card L) w γ α (j, false) + ∑ j, dimInProof c (card L) w γ α (j, true) =
      2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    simp only [dimInProof, wt, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, ← q, Nat.cast_sum,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos : 0 ≤ γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, dimInProof c (card L) w γ α (j, s) ≤ wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
      γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    by_contra! H
    linarith [H false, H true]
  exact ((cut_out_in_weight_gt_inl_condition hk hValuePosSideIdle h hc C α s).mono hs).congr fun x => by
    rw [inl_identity_side_idle e₁ e₂ e₃ hk h.mask hc C, one_identity_equivalence_loc q, one_mul]

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
