-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ArithmeticAction
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.InsertUnionCondition

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X) (T₀ : FamImpl B Z₀ W₀ V X₀)

def submoduleMembershipSumProductFormulas : (∀ p, SetoidMembership (fun v => X v × X₀ v) (fun _ : Q D => SubmoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (wt t T T₀ fun _ => univ) (submoduleConvexHullPerimeters t (fun _ => True) (ElimConditionPostNode univ) fun q z => z (mulEqZero D q))

def zModNodeConvexHull : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × ContinuousDifferentiableCondition t) × (Z₀ → ContinuousDifferentiableCondition t) ≃
    PostCarrierPostNode Z₀ W₀ X X₀ t × ContinuousDifferentiableCondition t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem arithmetic_action_gt :
    IsRationalTensorRestriction (tensorKroneckerProduct (tensorKroneckerProduct (mv_polynomial_iff_aeval_arithmetic_action T₀ fun _ => True) (arithmeticActionImpl t T)) (integralInProof (X := fun (_ : Z₀) _ => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) fun _ => evalIdentityPostNode t V ∅))
      (tensorKroneckerProduct (evalIdentityPostNode t V ∅) (submoduleMembershipSumProductFormulas t T T₀)) := by
  simp only [mv_polynomial_iff_aeval_arithmetic_action, arithmeticActionImpl, evalIdentityPostNode, submoduleMembershipSumProductFormulas, integral_eq_prod, mul_identity_equivalence_loc]
  refine mul_sum_sum_comm ((zModNodeConvexHull t).trans (toFunInvFunPostNode t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, toFunInvFunPostNode, finsuppDomLCongr, zModNodeConvexHull]
  rintro (v | q)
  · refine Loc.loc_in_proof_equivalence_loc (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [inlInrConvexHullPerimeters, inrIdentity, elimElimCondition, submoduleConvexHullPerimeters, toFunInvFunPostNode, zModNodeConvexHull, submodule_eq_mul, mul_comm]
  refine Loc.loc_in_proof_equivalence_loc (fun x : ((Z₀ × W₀) × PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) × (Z₀ → PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [inlInrConvexHullPerimeters, inrIdentity, elimElimCondition, submoduleConvexHullPerimeters, gen, cardLeN, Sum.elim_inr, Equiv.trans_apply, toFunInvFunPostNode, zModNodeConvexHull,
    Equiv.coe_fn_mk, loc_eq_elim, Option.elim_some, ite_eq_right_eq t (not_elim_condition q), prod_identity, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (mulEqZero D q)
  · have hk := loc_eq_update t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have hallImpl : adjoinEqTop (∀ ι, (x.2 ι).1 = loc_post_node t q (h.2 ι)) =
        adjoinEqTop ((x.2 x.1.1.1).1 = loc_post_node t q (h.2 x.1.1.1)) *
          adjoinEqTop (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = loc_post_node t q (h.2 ι)) := by
      rw [← submodule_eq_mul]
      refine propext_exacts_eq ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, hallImpl]
    rw [update_in_proof_convex_hull_perimeters t (fun ι => (x.2 ι).1) fun ι => loc_post_node t q (h.2 ι)]
    ring
  · simp [value_eq_zero_convex_hull_perimeters e]

def setoidMembershipSubmodule {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, SetoidMembership Y (fun _ : Q D => SubmoduleInProof Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem submodule_membership_univ (z₀ : B → Z₀) : submoduleMembershipSumProductFormulas t T T₀ = mvPowerSeriesDvdDiagonal (wt t T T₀ fun _ => univ) fun p h x =>
    submoduleConvexHullPerimeters t (ValuationConditionConjCondition univ) (ElimConditionPostNode univ) (fun q z => z (mulEqZero D q)) p h x *
      adjoinEqTop (∀ b, p ∈ inrIsBoundedRangeCons V (fun q => mulEqZero D q = b) → setoidMembershipSubmodule t (z₀ b) p x = h.1.2.1 b) := by
  rw [submoduleMembershipSumProductFormulas]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [submoduleConvexHullPerimeters]
  · by_cases e : x.1.1 = h.1.2.1 (mulEqZero D q) <;> simp [submoduleConvexHullPerimeters, gen, setoidMembershipSubmodule, e]

omit [Fintype B] [DecidableEq B] in
theorem univ_inl_setoid_membership_submodule {a : D.A} (ha : D.NodeCondition a) : ValuationConditionConjCondition univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem inr_identity_setoid_membership_submodule (b : B) : (inrIsBoundedRangeCons V fun q : Q D => ValuationConditionConjCondition univ q ∧ mulEqZero D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.subalgebraNodeCarrier b).1
  ⟨.inr (.inl a), inr_iff.2 ⟨univ_inl_setoid_membership_submodule h, ha⟩⟩

theorem x_identity_bound_setoid_membership_submodule (b : B) : sinInProof (xIdentityIsBoundedRangeCons D '' {q | mulEqZero D q = b}) - sinInProof (xIdentityIsBoundedRangeCons D '' {q | ValuationConditionConjCondition univ q ∧ mulEqZero D q = b}) ≤ ε := by
  have h : sinInProof (D.pos '' {a | D.node a = b ∧ D.NodeCondition a}) ≤ sinInProof (xIdentityIsBoundedRangeCons D '' {q | ValuationConditionConjCondition univ q ∧ mulEqZero D q = b}) := by
    refine eq_empty_or_nonempty_value_nonneg_le ?_ (bornology_is_bounded _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨univ_inl_setoid_membership_submodule ha.2, ha.1⟩, rfl⟩
  linarith [(hD.subalgebraNodeCarrier b).2, x_identity_bound (r := fun q => mulEqZero D q = b) hD fun _ h => h]

theorem submodule_ne_polynomial_setoid_membership_submodule (z₀ : B → Z₀) (h0 : submoduleMembershipSumProductFormulas t T T₀ ≠ 0) : submodulePostNode t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (labelledTensor (submoduleMembershipSumProductFormulas t T T₀) (D.elimPosSignElimination y)) ≤ F.val (labelledTensor (submodulePostNode t T T₀ (fun _ => univ) univ) (D.elimPosSignElimination y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (inrIsBoundedRangeCons V fun q : Q D => ValuationConditionConjCondition univ q ∧ mulEqZero D q = b) ⊆ inrIsBoundedRangeCons V fun q => mulEqZero D q = b :=
    fun b => inr_inclusion fun _ h => h.2
  have flagInProof : ∀ b, ∀ u ∈ inrIsBoundedRangeCons V fun q : Q D => ValuationConditionConjCondition univ q ∧ mulEqZero D q = b, ∀ (h : PostCarrierPostNode Z₀ W₀ X X₀ t) x,
      submoduleConvexHullPerimeters t (ValuationConditionConjCondition univ) (ElimConditionPostNode univ) (fun q z => z (mulEqZero D q)) u h x ≠ 0 → setoidMembershipSubmodule t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_inr v)
    · obtain ⟨hq, rfl⟩ := inr_iff.1 hu
      exact equivalence_in_proof (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := polynomial_identity_insert_union_condition F (D.elimPosSignElimination y) (wt t T T₀ fun _ => univ) (fun b => setoidMembershipSubmodule t (z₀ b)) (fun b h => h.1.2.1 b)
    (inr_identity_setoid_membership_submodule hD) hsub flagInProof
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => x_identity_bound_setoid_membership_submodule hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← submodule_membership_univ t T T₀ z₀, ← submodulePostNode] at v1
  simp only [inr_eq_x_identity] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨value_ne_zero_insert_union_condition (inr_identity_setoid_membership_submodule hD) hsub flagInProof (submodule_membership_univ t T T₀ z₀ ▸ h0), by linarith⟩

theorem submodule_ne_polynomial (h0 : T₀ ≠ 0) (hact : t.recInProof T ≠ 0) : submodulePostNode t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (labelledTensor (T₀.inrNode D.node) (Sum.elim y D.pos)) + F.val (labelledTensor (t.recInProof T) (D.elimPosSignElimination y)) ≤
      F.val (labelledTensor (submodulePostNode t T T₀ (fun _ => univ) univ) (D.elimPosSignElimination y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.sumSmallGt b := by
  have hc := (push_inl T₀).lam_ne_zero (push_ne_zero (node_ne_zero T₀ hD.g_eq_inl h0) _)
  have ha := (arithmetic_action_in_proof_arithmetic_action t T).lam_ne_zero hact
  have he := eval_identity_ne_zero_inl_inr (V := V) t
  have hp : integralInProof (X := fun (_ : Z₀) _ => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) (fun _ => evalIdentityPostNode t V ∅) ≠ 0 := integral_ne_zero fun _ => he
  have hres := arithmetic_action_gt t T T₀
  have hfull : submoduleMembershipSumProductFormulas t T T₀ ≠ 0 := fun h => hres.lam_ne_zero (value_ne_zero_of_isomorphic (value_ne_zero_of_isomorphic hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := submodule_ne_polynomial_setoid_membership_submodule t T T₀ hD F y (Function.ne_iff.1 h0).choose hfull
  refine ⟨hN, ?_⟩
  have v2 := F.finrank_bound hres (D.elimPosSignElimination y)
  rw [F.mul _ _ _ (value_ne_zero_of_isomorphic hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he hfull, F.integral_in_proof _ fun _ => he,
    le_antisymm (polynomial_le_sum t hD F y) (sum_le_polynomial t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.finrank_bound (push_inl T₀) (D.elimPosSignElimination y)
  rw [F.push', show D.elimPosSignElimination y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.finrank_bound (arithmetic_action_in_proof_arithmetic_action t T) (D.elimPosSignElimination y)]

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
