-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.InlInr

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X) (T₀ : FamImpl B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def distGt (ι : Z₀) :
    ∀ p, PostCarrierPostNode Z₀ W₀ X X₀ t → SetoidMembership (fun v => X v × X₀ v) (fun _ : Q D => SubmoduleInProof Z₀ W₀ t) p → ℚ :=
  submoduleConvexHullPerimeters t (ValuationConditionConjCondition (insert i H)) (ElimConditionPostNode (insert i H)) fun q z => if elimPostNode D q = some i then ι else z (mulEqZero D q)

def rangeConditionImage : (∀ p, SetoidMembership (fun v => X v × X₀ v) (fun _ : Q D => SubmoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (fun h : PostCarrierPostNode Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => distGt t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def submodulePostForallTrueLeft (ι : Z₀) : (∀ p, SetoidMembership (fun v => X v × X₀ v) (fun _ : Q D => SubmoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (wt t T T₀ (drop s (D.hMapNodePair i) ι)) (distGt t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem drop_eq_mul (b : B) (ι : Z₀) (h : PostCarrierPostNode Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = adjoinEqTop (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (adjoinEqTop (_ ≠ ι)), ← submodule_eq_mul]
  congr 1
  refine propext_exacts_eq ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem insert_iff_elim {H : Finset D.C} {i : D.C} {q : Q D} :
    ValuationConditionConjCondition (insert i H) q ↔ elimPostNode D q = some i ∨ ValuationConditionConjCondition H q := by
  rw [ValuationConditionConjCondition, ValuationConditionConjCondition, elim_condition_iff_elim_post_node, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem dist_gt_eq_submodule (ι : Z₀) {q : Q D} (hq : elimPostNode D q ≠ some i) (h : PostCarrierPostNode Z₀ W₀ X X₀ t) (x : SubmoduleInProof Z₀ W₀ t) :
    distGt t H i ι (.inr q) h x = submoduleConvexHullPerimeters t (ValuationConditionConjCondition H) (ElimConditionPostNode H) (fun q z => z (mulEqZero D q)) (.inr q) h x := by
  simp only [distGt, submoduleConvexHullPerimeters, insert_iff_elim, elim_condition_iff_elim_post_node, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem loc_identity_submodule_in_proof (ι : Z₀) {q : Q D} (hq : elimPostNode D q = some i) (h : PostCarrierPostNode Z₀ W₀ X X₀ t) (x : SubmoduleInProof Z₀ W₀ t) :
    distGt t H i ι (.inr q) h x = adjoinEqTop (q.isLeft → x.1.2 = h.1.2.2 (mulEqZero D q)) * adjoinEqTop (x.1.1 = ι) *
      (post t q (loc_post_node t q (h.2 ι)) x.2.2 * adjoinEqTop (∀ ι', ι' ≠ ι → x.2.1 ι' = loc_post_node t q (h.2 ι'))) := by
  simp only [distGt, submoduleConvexHullPerimeters, gen, cardLeN, insert_iff_elim, elim_condition_iff_elim_post_node, hq, true_or, ite_true, post_identity t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀)
include hD

theorem submodule_identity_post_forall_true_left : rangeConditionImage t T T₀ s H i = submodulePostNode t T T₀ s (insert i H) + ∑ ι, submodulePostForallTrueLeft t T T₀ s H i ι := by
  funext x
  simp only [rangeConditionImage, submodulePostNode, submodulePostForallTrueLeft, mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, drop_eq_mul]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, submoduleConvexHullPerimeters t (ValuationConditionConjCondition (insert i H)) (ElimConditionPostNode (insert i H)) (fun q z => z (mulEqZero D q)) p h (x p) =
      distGt t H i (h.1.2.1 (D.hMapNodePair i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : elimPostNode D q = some i <;> simp only [distGt, submoduleConvexHullPerimeters, hq, ite_true, ite_false]
      rw [elim_in_proof_post_node hD hq]
  simp only [right]
  rw [← sum_identity_convex_hull_perimeters (h.1.2.1 (D.hMapNodePair i)) fun ι => wt t T T₀ s h * ∏ p, distGt t H i ι p h (x p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.hMapNodePair i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem loc_identity_post_forall_true_left {q : Q D} (hq : elimPostNode D q = some i) (h : PostCarrierPostNode Z₀ W₀ X X₀ t) (x : SubmoduleInProof Z₀ W₀ t) :
    submoduleConvexHullPerimeters t (ValuationConditionConjCondition H) (ElimConditionPostNode H) (fun q z => z (mulEqZero D q)) (.inr q) h x =
      adjoinEqTop (q.isLeft → x.1.2 = h.1.2.2 (mulEqZero D q)) * adjoinEqTop (x.2.1 = fun ι => loc_post_node t q (h.2 ι)) := by
  simp only [submoduleConvexHullPerimeters, gen, exacts_eq t (not_elim_condition_post_node hi hq), not_elim_false_ne_true hD hi hq, IsEmpty.forall_iff,
    one_identity_convex_hull_perimeters, mul_one]

theorem submodule_identity_convex_hull_perimeters [Nonempty Z₀] :
    IsRationalTensorRestriction (rangeConditionImage t T T₀ s H i) (tensorKroneckerProduct (submodulePostNode t T T₀ s H) (famBoxPlanarTensorFamilies Z₀ (inrIsBoundedRangeCons V fun q => elimPostNode D q = some i))) := by
  rw [submodulePostNode, famBoxPlanarTensorFamilies, mul_identity_equivalence_loc]
  refine mul_sum_sum_comm (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.loc_in_proof_equivalence_loc (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [distGt, submoduleConvexHullPerimeters]
  by_cases hq : elimPostNode D q = some i
  · refine Loc.mpr_in_proof (fun (x : SubmoduleInProof Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [loc_identity_submodule_in_proof t H i _ hq, loc_identity_post_forall_true_left t hD hi hq, Equiv.refl_apply, inr_iff, hq,
      forall_true_left, update_in_proof_post_node]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← sum_identity_equivalence_loc (loc_post_node t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.loc_in_proof_equivalence_loc (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [dist_gt_eq_submodule t H i _ hq, hq]

theorem submodule_eval_identity_post_forall_true_left (ι : Z₀) : IsRationalTensorRestriction (tensorKroneckerProduct (submodulePostForallTrueLeft t T T₀ s H i ι) (evalIdentityPostNode t V ∅))
    (tensorKroneckerProduct (evalIdentityPostNode t V {i}) (submodulePostNode t T T₀ (drop s (D.hMapNodePair i) ι) H)) := by
  rw [submodulePostForallTrueLeft, evalIdentityPostNode, evalIdentityPostNode, submodulePostNode, mul_identity_equivalence_loc, mul_identity_equivalence_loc]
  refine mul_sum_sum_comm (toFunInvFunPostNode t fun _ => only (D.hMapNodePair i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, drop_eq_mul, drop_eq_mul]
    by_cases e : h.1.1.2.1 (D.hMapNodePair i) = ι
    · simp [toFunInvFunPostNode, e]
    have key : ∀ b, ¬only (D.hMapNodePair i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, toFunInvFunPostNode, finsuppDomLCongr, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.loc_in_proof_equivalence_loc (fun x => (x.2, x.1)) fun h _ x => by simp [distGt, submoduleConvexHullPerimeters, elimElimCondition, toFunInvFunPostNode]
  by_cases hb : mulEqZero D q = D.hMapNodePair i
  · refine Loc.subst (fun x : SubmoduleInProof Z₀ W₀ t × PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t => adjoinEqTop (elimPostNode D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.hMapNodePair i) ι (mulEqZero D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (mulEqZero D q) ≠ ι := by
      rw [mul_one, drop_eq_mul] at hh
      exact hb ▸ equivalence_in_proof (left_ne_zero_of_mul hh)
    by_cases hq : elimPostNode D q = some i
    · simp only [loc_identity_submodule_in_proof t H i _ hq, loc_identity_post_forall_true_left t hD hi hq, elimElimCondition, Sum.elim_inr, toFunInvFunPostNode, Equiv.coe_fn_mk,
        loc_eq_elim, loc_eq_update t _ _ q hc, hc, ite_eq_right_eq t (not_elim_condition q),
        post_identity t (elim_condition_iff_elim.2 hq), update_in_proof_priority_ble_le_of_ble_eq_true_ble_class, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [dist_gt_eq_submodule t H i _ hq, submoduleConvexHullPerimeters, gen, elimElimCondition, Sum.elim_inr, toFunInvFunPostNode, Equiv.coe_fn_mk,
        loc_eq_elim, loc_eq_update t _ _ q hc, hc, ite_eq_right_eq t (not_elim_condition q),
        ite_eq_right_eq t (mt elim_condition_iff_elim.1 hq), hq, IsEmpty.forall_iff, one_identity_convex_hull_perimeters, one_mul, Option.elim_some]
      rw [mul_left_comm, update_eq_mul t _ q hz fun ι => loc_post_node t q (h.1.2 ι), mul_assoc]
  · have hq : elimPostNode D q ≠ some i := mt (elim_in_proof_post_node hD) hb
    have hc : only (D.hMapNodePair i) ι (mulEqZero D q) = none := ite_eq_right hb
    refine Loc.loc_in_proof_equivalence_loc (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [dist_gt_eq_submodule t H i _ hq, submoduleConvexHullPerimeters, elimElimCondition, Sum.elim_inr, toFunInvFunPostNode, Equiv.coe_fn_mk,
      loc_eq_elim, loc_identity_post_node t _ _ q hc, hc, ite_eq_right_eq t (not_elim_condition q),
      ite_eq_right_eq t (mt elim_condition_iff_elim.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → EuclideanPlane) {U : ℝ}
  (hU : ∀ s, submodulePostNode t T T₀ s H ≠ 0 → F.val (labelledTensor (submodulePostNode t T T₀ s H) (D.elimPosSignElimination y)) ≤ U)
include hU

theorem polynomial_le_pos_post_forall_true_left [Nonempty Z₀] (h0 : rangeConditionImage t T T₀ s H i ≠ 0) :
    F.val (labelledTensor (rangeConditionImage t T T₀ s H i) (D.elimPosSignElimination y)) ≤
      U + sinInProof (D.pos '' {a | D.optionInProof a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := submodule_identity_convex_hull_perimeters t T T₀ s hD hi
  have hN : submodulePostNode t T T₀ s H ≠ 0 := fun h => hres.lam_ne_zero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.finrank_bound hres _).trans ((F.mul_le_max ..).trans (add_le_add (hU s hN) ?_))
  rw [polynomial_eq_log_equivalence_loc, inr_eq_x_identity]
  exact mul_le_mul_of_nonneg_right (x_identity_le_pos hD i) (Real.log_natCast_nonneg _)

theorem polynomial_le_sub (ι : Z₀) (h0 : submodulePostForallTrueLeft t T T₀ s H i ι ≠ 0) :
    F.val (labelledTensor (submodulePostForallTrueLeft t T T₀ s H i ι) (D.elimPosSignElimination y)) ≤ U - t.evalNeTop i := by
  have hres := submodule_eval_identity_post_forall_true_left t T T₀ s hD hi ι
  have hN : submodulePostNode t T T₀ (drop s (D.hMapNodePair i) ι) H ≠ 0 := fun h =>
    hres.lam_ne_zero (value_ne_zero_of_isomorphic h0 (eval_identity_ne_zero_inl_inr t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.finrank_bound hres (D.elimPosSignElimination y)).trans (F.mul_le_max ..)
  rw [F.mul _ _ _ h0 (eval_identity_ne_zero_inl_inr t)] at h
  linarith [hU _ hN, sum_le_polynomial t F y, polynomial_le_sum_inl_inr t hD F y i]

theorem polynomial_le_pos [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.vleft (D.elimPosSignElimination y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.evalNeTop i) (h0 : submodulePostNode t T T₀ s (insert i H) ≠ 0) :
    F.val (labelledTensor (submodulePostNode t T T₀ s (insert i H)) (D.elimPosSignElimination y)) ≤
      U + sinInProof (D.pos '' {a | D.optionInProof a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.elimPosSignElimination y) ≤ G := (F.vleft_bound_vleft_identity _).trans hG
  have differentiableOnEqExp := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hLogIdentityPostForallTrueLeft : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hG2Impl : 0 ≤ G * Real.log 2 := mul_nonneg ((F.value_nonneg_label_space_geometry _).trans hg) hLogIdentityPostForallTrueLeft.le
  have hV : 0 ≤ sinInProof (D.pos '' {a | D.optionInProof a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (value_nonneg_exists_flat (Set.toFinite _).isBounded) differentiableOnEqExp
  set R := (-1 : ℚ) • ∑ ι, submodulePostForallTrueLeft t T T₀ s H i ι with hR
  have hsum : submodulePostNode t T T₀ s (insert i H) = rangeConditionImage t T T₀ s H i + R := by
    rw [submodule_identity_post_forall_true_left t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have hCoeToNNRealIdentityPostForallTrueLeft : R ≠ 0 → F.val (labelledTensor R (D.elimPosSignElimination y)) ≤ U := fun h => by
    have := F.infinite_place_le_log_height _ (D.elimPosSignElimination y) (polynomial_le_sub t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg differentiableOnEqExp]
  rw [hsum] at h0 ⊢
  by_cases hI : rangeConditionImage t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [hCoeToNNRealIdentityPostForallTrueLeft h0]
  have hPost := polynomial_le_pos_post_forall_true_left t T T₀ s hD hi F y hU hI
  by_cases hR0Impl : R = 0
  · rw [hR0Impl, add_zero]
    linarith
  have hunit : F.val (labelledTensor (equalityTensor (A := Bool) univ) (D.elimPosSignElimination y)) ≤ G * Real.log 2 := (div_le_iff₀ hLogIdentityPostForallTrueLeft).1 hg
  exact (F.add _ _ _ hI hR0Impl h0).trans (add_le_add (max_le hPost (by linarith [hCoeToNNRealIdentityPostForallTrueLeft hR0Impl])) hunit)

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
