-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.InlInr

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D : NodePosSigmaData B}

def inlInrConvexHullPerimeters (hz : Q D → Prop) : ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → SetoidMembership X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => adjoinEqTop (x = h.1 v)
  | .inr q, h, x => adjoinEqTop (q.isLeft → x.2 = h.2.2 (mulEqZero D q)) * adjoinEqTop (hz q → x.1 = h.2.1 (mulEqZero D q))

def mv_polynomial_iff_aeval_arithmetic_action (T₀ : FamImpl B Z₀ W₀ V X₀) (hz : Q D → Prop) : (∀ p, SetoidMembership X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (fun h => T₀ h.2.1 h.2.2 h.1) (inlInrConvexHullPerimeters hz)

variable (T₀ : FamImpl B Z₀ W₀ V X₀)

theorem inr_gt_inl (x : ∀ p, SetoidMembership X₀ (fun _ : Q D => Z₀ × W₀) p) : mv_polynomial_iff_aeval_arithmetic_action T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, adjoinEqTop (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [mv_polynomial_iff_aeval_arithmetic_action, mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), inlInrConvexHullPerimeters, ← submodule_eq_mul, prod_identity, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact propext_exacts_eq ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (value_eq_zero_convex_hull_perimeters hvImpl.symm))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem inr_identity_convex_hull_perimeters (x : ∀ p, SetoidMembership X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.inrNode D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, adjoinEqTop (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [FamImpl.inrNode, adjoinEqTop, ite_mul, one_mul, zero_mul]

def cardBound {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, SetoidMembership Y (fun _ => M) p') → SetoidMembership Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.submatrixEqMul D.submatrixEqMul) q))

theorem push_inl : IsRationalTensorRestriction (push (Sum.map id Sum.inl) (T₀.inrNode D.node)) (mv_polynomial_iff_aeval_arithmetic_action (D := D) T₀ fun _ => True) := by
  refine IsRationalTensorRestriction.trans (T := mv_polynomial_iff_aeval_arithmetic_action T₀ fun q => q.isLeft)
    (IsRationalTensorRestriction.sub' cardBound fun z => by rw [inr_gt_inl, push, inr_identity_convex_hull_perimeters]; rfl) ?_
  refine mul_sum_sum_comm (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.loc_in_proof_equivalence_loc id fun _ _ _ => rfl
  · exact Loc.loc_in_proof_equivalence_loc id fun _ _ _ => by simp [inlInrConvexHullPerimeters]
  · exact Loc.mpr_in_proof (fun _ _ => 1) (fun (x : Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [inlInrConvexHullPerimeters] using (sum_identity_equivalence_loc (h.2.1 (mulEqZero D (.inr j))) fun _ => 1).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem node_ne_zero (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.inrNode D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [inr_identity_convex_hull_perimeters, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (value_eq_zero_convex_hull_perimeters fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (value_eq_zero_convex_hull_perimeters fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _

variable (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X)

def inrIdentity : ∀ p, (∀ v, X v) × ContinuousDifferentiableCondition t → SetoidMembership X (fun _ : Q D => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) p → ℚ
  | .inl v, h, x => adjoinEqTop (x = h.1 v)
  | .inr q, h, x => evalEqUniv t (ElimConditionPostNode univ q) q (loc_post_node t q h.2) x.1 x.2

def arithmeticActionImpl : (∀ p, SetoidMembership X (fun _ : Q D => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) p) → ℚ := mvPowerSeriesDvdDiagonal (fun h => postInProof t T h.2.1 h.1) (inrIdentity t)

def inlInrArithmeticAction : ∀ p, SetoidMembership X t.SetoidMembershipSignElimination p → SetoidMembership X (fun _ : Q D => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (PostCarrier t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem univ_inl_arithmetic_action (a : D.A) (l l' : t.FrameCondition) (m : t.TrdegOverCondition) (o : PostCarrier t) :
    evalEqUniv t (ElimConditionPostNode univ (.inl a)) (.inl a) (l, m) (l', m) o = adjoinEqTop (D.optionInProof a = none → l' = l) := by
  cases h : D.optionInProof a with
  | none => rw [ite_eq_right_eq t (by simp [ElimConditionPostNode, elimPostNode, h])]; simp
  | some i => rw [post_identity t ⟨i, mem_univ i, h⟩]; simp [post]

theorem arithmetic_action_identity_arithmetic_action (x : ∀ p, SetoidMembership X t.SetoidMembershipSignElimination p) : t.recInProof T x = arithmeticActionImpl t T fun p => inlInrArithmeticAction t p (x p) := by
  rw [arithmeticActionImpl, mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, SignTypeValCondition.recInProof]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, inrIdentity, inlInrArithmeticAction, univ_inl_arithmetic_action, post_identity t (elim_condition_iff.2 (mem_univ _)),
        ite_eq_right_eq t not_elim_condition_inr, prod_identity, post, loc_post_node, Function.update_self, prod_const_one, one_identity_convex_hull_perimeters, postInProof]
      split_ifs with hx
      · rw [one_identity_equivalence_loc hx]
        ring
      · rw [value_eq_zero_convex_hull_perimeters hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (ite_eq_right_eq t not_elim_condition_inr ..).trans (value_eq_zero_convex_hull_perimeters fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (value_eq_zero_convex_hull_perimeters hvImpl.symm))

theorem arithmetic_action_in_proof_arithmetic_action : IsRationalTensorRestriction (t.recInProof T) (arithmeticActionImpl t T) := IsRationalTensorRestriction.sub' (inlInrArithmeticAction t) (arithmetic_action_identity_arithmetic_action t T)

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
