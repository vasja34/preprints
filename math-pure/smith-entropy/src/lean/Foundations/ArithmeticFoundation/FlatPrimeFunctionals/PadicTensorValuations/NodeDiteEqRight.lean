-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.LinearIndependentIdentity
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.MaximalIdealIdentity
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.NodeCarrier

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {V : Type} {EvalElimCondition Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]

def castSuccSucc {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev LeadInlCarrier (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, castSuccSucc q s.2 = s.1}

def nodeNodeDiteEqRight (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) : EuclideanPlane := ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def famNodeDiteEqRight (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (m R : ℕ) :
    FamImpl (V → Fin m) ((∀ v, EvalElimCondition v) × Fin R) (∀ v, Wo v) (LeadInlCarrier V m) fun s => EvalElimCondition s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, castSuccSucc q v = t then ((z h.choose).1 v, w h.choose v) else x ⟨(t, v), h⟩

theorem injective_in_proof_node_dite_eq_right {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => castSuccSucc q v := by
  intro q q' h
  funext u
  have hu := congrFun h u
  by_cases huv : u = v <;> simpa [castSuccSucc, huv] using hu

private theorem t_identity_node_dite_eq_right {m : ℕ} {t : V → Fin (m + 1)} {v : V}
    (h : ∀ u, t u ≠ if u = v then Fin.last m else 0) : ∃ q : V → Fin m, castSuccSucc q v = t := by
  have hq : ∀ u, ∃ i : Fin m, (if u = v then i.castSucc else i.succ) = t u := fun u => by
    have hu := h u
    split_ifs at hu ⊢
    exacts [Fin.exists_castSucc_eq.2 hu, Fin.exists_succ_eq.2 hu]
  choose q hq using hq
  exact ⟨q, funext hq⟩

instance [Nonempty V] (m : ℕ) : Nonempty (LeadInlCarrier V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [castSuccSucc, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem card_bound_node_dite_eq_right (m : ℕ) :
    Fintype.card (LeadInlCarrier V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  have hu : ∀ s : LeadInlCarrier V m, ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 := fun s => by
    by_contra h
    exact s.2 (t_identity_node_dite_eq_right (not_exists.1 h))
  choose u hu using hu
  let f : LeadInlCarrier V m × Fin (m + 1) → (V × V) × (V → Fin (m + 1)) := fun p =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)
  have hf : Function.Injective f := by
    rintro ⟨s, j⟩ ⟨s', j'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨hvImpl, hIdealGtElim⟩, ht⟩ := h
    rw [← hIdealGtElim] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) hvImpl)) (by simpa using congrFun ht (u s))
    by_cases hw : w = u s
    · rw [hw, hu s, hvImpl, hIdealGtElim, hu s']
    · simpa [hw] using congrFun ht w
  simpa [sq] using Fintype.card_le_of_injective f hf

theorem norm_le_sum_node_dite_eq_right (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖nodeNodeDiteEqRight y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  have h1 : ‖∑ u, ((s.1 u : ℕ) : ℝ) • y u‖ ≤ m * ∑ u, ‖y u‖ := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)
  have h2 := single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ s.2)
  exact (norm_add_le _ _).trans (by linarith)

section nodePadicTensorValuations
open FiniteZeroMemFintypeSumTheory
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def inrInlNodeDiteEqRight (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × NodeCarrier node) : LeadInlCarrier V m ⊕ A :=
  if h : ∃ q : V → Fin m, castSuccSucc q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem inr_inl_eq_inr_node_dite_eq_right (q : V → Fin m) (v : V) (a : NodeCarrier node) :
    inrInlNodeDiteEqRight node (castSuccSucc q v) (v, a) = .inr (a q) := by
  have h : ∃ q' : V → Fin m, castSuccSucc q' v = castSuccSucc q v := ⟨q, rfl⟩
  rw [inrInlNodeDiteEqRight, dite_eq_left h, injective_in_proof_node_dite_eq_right v h.choose_spec]

private theorem inr_inl_eq_inl (s : LeadInlCarrier V m) (a : NodeCarrier node) : inrInlNodeDiteEqRight node s.1.1 (s.1.2, a) = .inl s :=
  dite_eq_right s.2

open Classical in
private theorem inr_identity_convex_hull_perimeters {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
    (S : FamImpl B Z W P X) {node : A → B} (a₀ : NodeCarrier node) (x : ∀ p, SetoidMembership X (fun _ : A => Z × W) p) :
    S.inrNode node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v) else 0 := by
  rw [FamImpl.inrNode, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single (fun b => (x (.inr (a₀ b))).1, fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext ⟨fun h b a ha => ha ▸ h a, fun h a => h _ a rfl⟩
  · intro inrEqPow hzw
    refine ite_eq_right fun h => hzw ?_
    have hb : ∀ b, x (.inr (a₀ b)) = (inrEqPow.1 b, inrEqPow.2 b) := fun b => by simpa only [(a₀ b).2] using h (a₀ b)
    simp only [hb]

private theorem arithmetic_action_gt (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (R : ℕ) (hn : Function.Surjective node) :
    IsRationalTensorRestriction (tensorKroneckerProduct (integralInProof (X := fun _ _ => ∀ v, EvalElimCondition v × Wo v) fun t => subalgebraNodeCarrier (inrInlNodeDiteEqRight node t) T)
      (integralInProof (X := fun _ _ => Fin R) fun q => equalityTensor (({a | node a = q} : Finset A).map .inr)))
      ((famNodeDiteEqRight T m R).inrNode node) := by
  classical
  obtain ⟨a₀⟩ := node_carrier_node hn
  refine IsRationalTensorRestriction.sub' (fun p x => match p with
    | .inl s => x.1 s.1.1 s.1.2
    | .inr a => ((fun v => (x.1 (castSuccSucc (node a) v) v).1, x.2 (node a)), fun v => (x.1 (castSuccSucc (node a) v) v).2))
    fun z => ?_
  simp only [inr_identity_convex_hull_perimeters _ a₀, tensorKroneckerProduct, integralInProof, subalgebraNodeCarrier, subalgebra_identity_private T a₀, equalityTensor, Fintype.prod_ite_zero, prod_const_one,
    ite_zero_mul_ite_zero, mul_one, fun q => (a₀ q).2, forall_mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.inr_apply]
  refine if_congr ⟨fun h q a ha => ?_, fun h => ⟨fun t v a => ?_, fun q a ha a' ha' => ?_⟩⟩
    (prod_congr rfl fun t _ => congrArg T (funext fun v => ?_)) rfl
  ·
    have hValueNeZeroNodeDiteEqRight : ∀ v, (z (.inr a)).1 (castSuccSucc q v) v = (z (.inr (a₀ q))).1 (castSuccSucc q v) v := fun v => by
      simpa only [inr_inl_eq_inr_node_dite_eq_right, Function.update_self] using h.1 (castSuccSucc q v) v (Function.update a₀ q ⟨a, ha⟩)
    simp only [ha, hValueNeZeroNodeDiteEqRight, h.2 q a ha _ (a₀ q).2]
  · by_cases ht : ∃ q : V → Fin m, castSuccSucc q v = t
    · obtain ⟨q, rfl⟩ := ht
      have hq := h q (a q) (a q).2
      simp only [(a q).2, Prod.mk.injEq] at hq
      rw [inr_inl_eq_inr_node_dite_eq_right, inr_inl_eq_inr_node_dite_eq_right]
      exact Prod.ext (congrFun hq.1.1 v) (congrFun hq.2 v)
    · rw [inr_inl_eq_inl ⟨(t, v), ht⟩, inr_inl_eq_inl ⟨(t, v), ht⟩]
  · have h1 := congrArg (·.1.2) (h q a ha)
    have h2 := congrArg (·.1.2) (h q a' ha')
    simp only [ha, ha'] at h1 h2
    exact h1.trans h2.symm
  · by_cases ht : ∃ q : V → Fin m, castSuccSucc q v = t
    · simp only [inrInlNodeDiteEqRight, dite_eq_left ht, ht.choose_spec]
    · simp only [inrInlNodeDiteEqRight, dite_eq_right ht]

private theorem polynomial_bound_node_dite_eq_right (G : Flat) {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ) [Nonempty (Fin R)]
    (hn : Function.Surjective node) (y : LeadInlCarrier V m → EuclideanPlane) (pos : A → EuclideanPlane) :
    ∑ t, G.val (labelledTensor (subalgebraEquivPermRangeChainData T (NodeCarrier node)) (Sum.elim y pos ∘ inrInlNodeDiteEqRight node t)) +
      (∑ q, sinInProof (reduceOrder node pos q)) * Real.log R ≤ G.val (labelledTensor ((famNodeDiteEqRight T m R).inrNode node) (Sum.elim y pos)) := by
  have := node_carrier_node hn
  refine le_trans ?_ (G.finrank_bound (arithmetic_action_gt T R hn) _)
  rw [G.mul _ _ _ (integral_ne_zero fun t => subalgebra_ne_zero _ h0) (integral_ne_zero fun q => ne_iff_arbitrary _),
    G.integral_in_proof _ fun t => subalgebra_ne_zero _ h0, G.integral_in_proof _ fun q => ne_iff_arbitrary _, sum_mul]
  refine add_le_add (sum_le_sum fun t _ => polynomial_bound_node_carrier _ _ _ _) (le_of_eq (sum_congr rfl fun q _ => ?_))
  rw [polynomial_in_proof_node_carrier G hn, Fintype.card_fin]

private theorem sum_identity_kernel (y : V → EuclideanPlane) (q : V → Fin m) (v : V) :
    nodeNodeDiteEqRight y (castSuccSucc q v, v) = ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [nodeNodeDiteEqRight, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), add_right_comm, add_smul,
    one_smul]
  simp only [castSuccSucc, ite_true, Fin.val_castSucc, add_right_inj]
  exact sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]

private theorem elim_pos_node_dite_eq_right (y : V → EuclideanPlane) (pos : A → EuclideanPlane) (p : V × NodeCarrier node) :
    ∑ t, (Sum.elim (fun s : LeadInlCarrier V m => nodeNodeDiteEqRight y s.1) pos (inrInlNodeDiteEqRight node t p) - nodeNodeDiteEqRight y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (injective_in_proof_node_dite_eq_right p.1) _ _ (fun t ht => ?_) fun q => ?_).symm
  · rw [inr_inl_eq_inl ⟨(t, p.1), ht⟩, Sum.elim_inl, sub_self]
  · rw [inr_inl_eq_inr_node_dite_eq_right, sum_identity_kernel, Sum.elim_inr]

private theorem card_le_polynomial_node_dite_eq_right (G : Flat) {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} (y : V → EuclideanPlane) {c : ℝ} (intermediateFieldAdjoinVleftIdentityLeRfl : PolynomialVleftCondition G T y c)
    (hn : Function.Surjective node) (pos : A → EuclideanPlane) :
    (m + 1) ^ Fintype.card V * G.val (labelledTensor T y) + (∑ q, sinInProof (reduceOrder node pos q)) * c ≤ ∑ t,
      G.val (labelledTensor (subalgebraEquivPermRangeChainData T (NodeCarrier node)) (Sum.elim (fun s => nodeNodeDiteEqRight y s.1) pos ∘ inrInlNodeDiteEqRight node t)) := by
  have := node_carrier_node hn
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card (V → Fin (m + 1)) : ℝ) = N := ⟨_, rfl⟩
  have inlInr : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  let k : NodeCarrier node → EuclideanPlane := fun a =>
    N⁻¹ • (∑ q, pos (a q) + -∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u)
  have hk : N * Flat.vleft k = ∑ q, sinInProof (reduceOrder node pos q) := by
    rw [vleft_identity_euclidean_plane _ (inv_pos.2 inlInr).le, vleft_identity_convex_hull_perimeters, vleft_eq_reduce_order hn, mul_inv_cancel_left₀ inlInr.ne']
  refine le_trans ?_ (card_le_polynomial G _ _ (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + k p.2) fun p => ?_)
  · rw [← hk, hN, show (m + 1 : ℝ) ^ Fintype.card V = N by simp [← hN]]
    linarith [mul_le_mul_of_nonneg_left (intermediateFieldAdjoinVleftIdentityLeRfl _ k) inlInr.le]
  · rw [hN, smul_add, smul_inv_smul₀ inlInr.ne', ← sub_eq_add_neg, ← elim_pos_node_dite_eq_right, ← hN, Nat.cast_smul_eq_nsmul,
      ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [nodeNodeDiteEqRight, Function.comp_apply]; abel

end nodePadicTensorValuations

theorem fam_ne_card (G : Flat) [Nonempty V] {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → EuclideanPlane) {c : ℝ}
    (intermediateFieldAdjoinVleftIdentityLeRfl : PolynomialVleftCondition G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((famNodeDiteEqRight T m R).finrankEqSubmodule ν).fderivEqMul u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (labelledTensor T y) - ε) ≤
        G.val (labelledTensor (((famNodeDiteEqRight T m R).finrankEqSubmodule ν).fderivEqMul u θ) fun s => nodeNodeDiteEqRight y s.1) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hR' : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hNeInProof : famNodeDiteEqRight T m R ≠ 0 := by
    refine Function.ne_iff.2 ⟨fun _ => (fun v => (x v).1, ⟨0, hR⟩), Function.ne_iff.2 ⟨fun _ v => (x v).2,
      Function.ne_iff.2 ⟨fun s => x s.1.2, ?_⟩⟩⟩
    simpa [famNodeDiteEqRight] using hx
  refine linear_independent_identity G hNeInProof _ _ (fun A _ _ node pos hn => ?_) hε
  have differentiableOnEqExp : Real.log (Fintype.card (∀ v, Wo v)) = ∑ v, Real.log (Fintype.card (Wo v)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x v).2⟩).ne']
  have hReduceOrderEqRange : 0 ≤ ∑ q, sinInProof (reduceOrder node pos q) :=
    sum_nonneg fun q _ => value_nonneg_exists_flat ((Set.toFinite _).image _).isBounded
  have hLogNonnegTagCondition := mul_le_mul_of_nonneg_left hc hReduceOrderEqRange
  have hprodImpl := polynomial_bound_node_dite_eq_right G h0 R hn (fun s => nodeNodeDiteEqRight y s.1) pos
  have hILtBase := card_le_polynomial_node_dite_eq_right G y intermediateFieldAdjoinVleftIdentityLeRfl hn pos
  rw [differentiableOnEqExp]
  linarith

end ArithmeticProofFramework.FlatRealization
