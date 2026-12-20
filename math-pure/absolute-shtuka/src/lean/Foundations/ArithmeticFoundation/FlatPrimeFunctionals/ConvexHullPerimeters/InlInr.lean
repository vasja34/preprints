-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.IsBoundedRangeCons

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : NodePosSigmaData B}
  (t : SignTypeValCondition D Z W)

theorem sum_eq_log_inl_inr : ∑ b, t.sumSmallGt b = ∑ b, sinInProof (D.valuationIdentityLength b) * Real.log (Fintype.card t.FrameCondition) +
    ∑ j, D.lengthInProof j * Real.log (Fintype.card t.TrdegOverCondition) := by
  simp only [SignTypeValCondition.sumSmallGt, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem inl_gt_identity :
    IsRationalTensorRestriction (tensorKroneckerProduct (inlGt (fun _ : B => t.FrameCondition) fun b => inrIsBoundedRangeCons V fun q : Q D => q.isLeft ∧ mulEqZero D q = b)
      (inlGt (fun _ : D.J => t.TrdegOverCondition) fun j => inrIsBoundedRangeCons V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (evalIdentityPostNode t V ∅) := by
  rw [inlGt, inlGt, mul_identity_equivalence_loc]
  refine mul_sum_sum_comm (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.loc_in_proof_equivalence_loc (fun _ => Classical.arbitrary _) fun h _ x => by simp [elimElimCondition, DistConditionLabelSpaceGeometry]
  have hf : ∀ (h : ContinuousDifferentiableCondition t) (k : PriorityBleLeOfBleEqTrueBleClass t), elimElimCondition t V ∅ (.inr q) h (k, Classical.arbitrary _) = adjoinEqTop (k = loc_post_node t q h) :=
    fun h k => ite_eq_right_eq t (not_elim_condition q) ..
  rcases q with a | j | j
  · exact Loc.loc_post_node (loc_post_node t (.inl a)) _ (fun x k => adjoinEqTop (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [loc_post_node, mulEqZero, DistConditionLabelSpaceGeometry]
  · exact Loc.loc_post_node (loc_post_node t (.inr (.inl j))) _ (fun x k => adjoinEqTop (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [loc_post_node, DistConditionLabelSpaceGeometry]
  · exact Loc.loc_post_node (loc_post_node t (.inr (.inr j))) _ (fun x k => adjoinEqTop (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [loc_post_node, DistConditionLabelSpaceGeometry]

theorem eval_identity_ne_zero_inl_inr : evalIdentityPostNode t V ∅ ≠ 0 :=
  (inl_gt_identity t).lam_ne_zero (value_ne_zero_of_isomorphic (inl_gt_ne_zero _ _) (inl_gt_ne_zero _ _))

theorem sum_le_polynomial (F : Flat) (y : V → EuclideanPlane) :
    ∑ b, t.sumSmallGt b ≤ F.val (labelledTensor (evalIdentityPostNode t V ∅) (D.elimPosSignElimination y)) := by
  have h := F.finrank_bound (inl_gt_identity t) (D.elimPosSignElimination y)
  rw [F.mul _ _ _ (inl_gt_ne_zero _ _) (inl_gt_ne_zero _ _), polynomial_eq_log, polynomial_eq_log] at h
  simpa only [inr_eq_x_identity, x_identity_identity, x_identity_identity_is_bounded_range_cons, sum_eq_log_inl_inr] using h

def DifferentiableOnIccCondition (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.hMapPostNode j ∈ H
  | q => ¬ElimConditionPostNode H q

def inlInrContinuousDifferentiableCondition (H : Finset D.C) : V ⊕ Q D → ContinuousDifferentiableCondition t × PostCarrier t → PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => evalEqUniv t (ElimConditionPostNode H (.inl a)) (.inl a) (loc_post_node t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    adjoinEqTop (x.2 j = h.2 j) * if D.hMapPostNode j ∈ H then 1 else adjoinEqTop (x.1 = loc_post_node t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => adjoinEqTop (x.1 = loc_post_node t (.inr (.inr j)) h.1) *
    if D.hMapPostNode j ∈ H then t.η j (h.1.1 (D.nodeDist j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem elim_condition_iff {H : Finset D.C} {j : D.J} : ElimConditionPostNode H (.inr (.inl j)) ↔ D.hMapPostNode j ∈ H := by simp [ElimConditionPostNode, elimPostNode]

omit [Fintype B] [DecidableEq B] in
theorem not_elim_condition_inr {H : Finset D.C} {j : D.J} : ¬ElimConditionPostNode H (.inr (.inr j)) := by simp [ElimConditionPostNode, elimPostNode]

omit [DecidableEq V] in
theorem matrix_eq_add_inl_inr (H : Finset D.C) : evalIdentityPostNode t V H = mvPowerSeriesDvdDiagonal (fun _ => 1) (inlInrContinuousDifferentiableCondition t H) := by
  funext x
  simp only [evalIdentityPostNode, mvPowerSeriesDvdDiagonal, one_mul, Fintype.sum_prod_type (α₁ := ContinuousDifferentiableCondition t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, elimElimCondition, inlInrContinuousDifferentiableCondition, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [ite_eq_right_eq t not_elim_condition_inr]
    by_cases hj : D.hMapPostNode j ∈ H
    · simp [post_identity t (elim_condition_iff.2 hj), hj, post, loc_post_node, mul_comm]
    · simp [ite_eq_right_eq t (mt elim_condition_iff.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [inlInrContinuousDifferentiableCondition, value_eq_zero_convex_hull_perimeters hj.symm])

theorem eval_identity_eq_inr (H : Finset D.C) :
    IsRationalTensorRestriction (evalIdentityPostNode t V H) (tensorKroneckerProduct (tensorKroneckerProduct (inlGt (fun _ : B => t.FrameCondition) fun b => inrIsBoundedRangeCons V fun q : Q D => DifferentiableOnIccCondition H q ∧ mulEqZero D q = b)
      (inlGt (fun _ : D.J => t.TrdegOverCondition) fun j => inrIsBoundedRangeCons V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.hMapPostNode j ∉ H ∧ q = .inr (.inl j))))
      (inlGt t.Dc fun j => inrIsBoundedRangeCons V fun q : Q D => q = .inr (.inl j) ∨ (D.hMapPostNode j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [matrix_eq_add_inl_inr, inlGt, inlGt, inlGt, mul_identity_equivalence_loc, mul_identity_equivalence_loc]
  refine mul_sum_sum_comm (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.loc_in_proof_convex_hull_perimeters (equivalence_gt (equivalence_gt (equivalence_dist_condition _ p) (equivalence_dist_condition _ p))
    (equivalence_dist_condition _ p)) id (inlInrContinuousDifferentiableCondition t H p) ?_ (fun h _ y => by rw [submodule_eq_mul, submodule_eq_mul]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : ElimConditionPostNode H (.inl a)
    · simp [inlInrContinuousDifferentiableCondition, post_identity t ha, post]
    · simp [inlInrContinuousDifferentiableCondition, loc_post_node, hl (D.node a) (inr_iff.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.hMapPostNode j ∈ H
    · simp [inlInrContinuousDifferentiableCondition, hj, hcj]
    · simp [inlInrContinuousDifferentiableCondition, loc_post_node, hj, hcj, hm j (by simp [hj]), hl (D.nodeDist j) (inr_iff.2 ⟨mt elim_condition_iff.1 hj, rfl⟩)]
  · have hmjImpl := hm j (by simp)
    by_cases hj : D.hMapPostNode j ∈ H
    · simp [inlInrContinuousDifferentiableCondition, loc_post_node, hj, hmjImpl, hc j (by simp [hj]), hl (D.nodeDist j) (inr_iff.2 ⟨hj, rfl⟩)]
    · simp [inlInrContinuousDifferentiableCondition, loc_post_node, hj, hmjImpl]

theorem polynomial_le_log_inl_inr (F : Flat) (y : V → EuclideanPlane) (H : Finset D.C) :
    F.val (labelledTensor (evalIdentityPostNode t V H) (D.elimPosSignElimination y)) ≤
      ∑ b, sinInProof (xIdentityIsBoundedRangeCons D '' {q | DifferentiableOnIccCondition H q ∧ mulEqZero D q = b}) * Real.log (Fintype.card t.FrameCondition) +
        ∑ j, D.lengthInProof j * Real.log (Fintype.card t.TrdegOverCondition) - ∑ j with D.hMapPostNode j ∈ H,
          D.lengthInProof j * (Real.log (Fintype.card t.TrdegOverCondition) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.finrank_bound (eval_identity_eq_inr t H) _).trans ?_
  rw [F.mul _ _ _ (value_ne_zero_of_isomorphic (inl_gt_ne_zero _ _) (inl_gt_ne_zero _ _)) (inl_gt_ne_zero _ _),
    F.mul _ _ _ (inl_gt_ne_zero _ _) (inl_gt_ne_zero _ _), polynomial_eq_log, polynomial_eq_log, polynomial_eq_log, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [inr_eq_x_identity]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.hMapPostNode j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, x_identity_eq_zero, x_identity_identity_is_bounded_range_cons, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, x_identity_eq_zero, or_comm (a := _ = Sum.inr (Sum.inr j)),
      x_identity_identity_is_bounded_range_cons, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀)
include hD

theorem polynomial_le_sum (F : Flat) (y : V → EuclideanPlane) :
    F.val (labelledTensor (evalIdentityPostNode t V ∅) (D.elimPosSignElimination y)) ≤ ∑ b, t.sumSmallGt b := by
  refine (polynomial_le_log_inl_inr t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, sum_eq_log_inl_inr]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (x_identity_bound hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem sub_bound_inl_inr (i : D.C) :
    sinInProof (xIdentityIsBoundedRangeCons D '' {q | DifferentiableOnIccCondition {i} q ∧ mulEqZero D q = D.hMapNodePair i}) ≤ sinInProof (D.valuationIdentityLength (D.hMapNodePair i)) - D.filterAffineMap i := by
  refine le_trans (eq_empty_or_nonempty_value_nonneg_le ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (elim_condition_iff_elim.2 h)⟩, rfl⟩
  · exact .inl ⟨D.submatrixEqMul j, ⟨hq.2, fun h => hq.1 (elim_condition_iff_elim.2 ((hD.hOptionIdentity j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem polynomial_le_sum_inl_inr (F : Flat) (y : V → EuclideanPlane) (i : D.C) :
    F.val (labelledTensor (evalIdentityPostNode t V {i}) (D.elimPosSignElimination y)) ≤ ∑ b, t.sumSmallGt b - t.evalNeTop i := by
  refine (polynomial_le_log_inl_inr t F y {i}).trans ?_
  have h : ∑ b, sinInProof (xIdentityIsBoundedRangeCons D '' {q | DifferentiableOnIccCondition {i} q ∧ mulEqZero D q = b}) ≤ ∑ b, sinInProof (D.valuationIdentityLength b) - D.filterAffineMap i := by
    rw [← add_sum_erase _ _ (mem_univ (D.hMapNodePair i)), ← add_sum_erase _ _ (mem_univ (D.hMapNodePair i))]
    have := sum_le_sum (s := univ.erase (D.hMapNodePair i)) fun b _ =>
      x_identity_bound (r := fun q => DifferentiableOnIccCondition {i} q ∧ mulEqZero D q = b) hD fun _ h => h.2
    linarith [sub_bound_inl_inr hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.FrameCondition))
  simp only [mem_singleton, sum_eq_log_inl_inr, SignTypeValCondition.evalNeTop, ← sum_mul]
  linarith

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
