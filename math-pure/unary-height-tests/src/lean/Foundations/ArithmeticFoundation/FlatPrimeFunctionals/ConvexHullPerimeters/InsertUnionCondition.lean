-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.EquivalenceLoc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def InsertUnionCondition (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop := ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem polynomial_bound_insert_union_condition (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P} (hS : S.Nonempty)
    (hT : ∀ x, T x ≠ 0 → InsertUnionCondition S c x) (q : P) :
    F.val (labelledTensor (fun x => adjoinEqTop (InsertUnionCondition (insert q S) c x) * T x) y) ≤
      F.val (labelledTensor T y) + (sinInProof (y '' (insert q S : Finset P)) - sinInProof (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← range_identity_equivalence_loc F, ← range_identity_equivalence_loc F]
  refine le_trans (F.finrank_bound (IsRationalTensorRestriction.sub' (fun v x => (x, c v x)) fun x => ?_) y) (F.polynomial_bound T y S hS c hT q)
  by_cases h0 : T x = 0
  · simp [h0]
  have h : InsertUnionCondition (insert q S) c x ↔ ∀ u ∈ S, c u (x u) = c q (x q) := by
    refine ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self ..), fun h u hu v hvImpl => ?_⟩
    have key : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw => by
      rcases mem_insert.1 hw with rfl | hw
      exacts [rfl, h w hw]
    rw [key u hu, key v hvImpl]
  simp only [propext_exacts_eq h, exacts_one_identity_eq, ite_mul, one_mul, zero_mul]

theorem polynomial_bound_flat (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → InsertUnionCondition S c x) (R : Finset P) :
    F.val (labelledTensor (fun x => adjoinEqTop (InsertUnionCondition (R ∪ S) c x) * T x) y) ≤
      F.val (labelledTensor T y) + (sinInProof (y '' (R ∪ S : Finset P)) - sinInProof (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have e : (fun x => adjoinEqTop (InsertUnionCondition (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, one_identity_equivalence_loc (hT x h0), one_mul]
    rw [e, empty_union, sub_self, zero_mul, add_zero]
  | insert q R _ ih =>
    have h := polynomial_bound_insert_union_condition F y (fun x => adjoinEqTop (InsertUnionCondition (R ∪ S) c x) * T x) c (hS.mono subset_union_right)
      (fun x hx => equivalence_in_proof (left_ne_zero_of_mul hx)) q
    have e : (fun x => adjoinEqTop (InsertUnionCondition (insert q R ∪ S) c x) * T x) =
        fun x => adjoinEqTop (InsertUnionCondition (insert q (R ∪ S)) c x) * (adjoinEqTop (InsertUnionCondition (R ∪ S) c x) * T x) := funext fun x => by
      rw [← mul_assoc, ← submodule_eq_mul, insert_union]
      congr 1
      exact propext_exacts_eq ⟨fun h => ⟨h, fun u hu v hvImpl => h u (mem_insert_of_mem hu) v (mem_insert_of_mem hvImpl)⟩, And.left⟩
    rw [e, insert_union]
    linarith

theorem polynomial_bound_insert_union_condition_convex_hull_perimeters (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M) {S S' : B → Finset P}
    (hS : ∀ b, (S b).Nonempty) (extInsertUnionCondition : ∀ b, S b ⊆ S' b) (hT : ∀ x, T x ≠ 0 → ∀ b, InsertUnionCondition (S b) (c b) x)
    (β : Finset B) :
    F.val (labelledTensor (fun x => adjoinEqTop (∀ b ∈ β, InsertUnionCondition (S' b) (c b) x) * T x) y) ≤
      F.val (labelledTensor T y) + (∑ b ∈ β, (sinInProof (y '' S' b) - sinInProof (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | insert b β hb ih =>
    have h := polynomial_bound_flat F y (fun x => adjoinEqTop (∀ b ∈ β, InsertUnionCondition (S' b) (c b) x) * T x) (c b) (hS b)
      (fun x hx => hT x (right_ne_zero_of_mul hx) b) (S' b)
    rw [union_eq_left.2 (extInsertUnionCondition b)] at h
    simp only [forall_mem_insert, submodule_eq_mul, mul_assoc, sum_insert hb]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem exists_ne_zero_of_sum_ne_zero_key [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : ∀ p, X p → M} {S : Finset P} {ζ : H → M}
    (hf : ∀ u ∈ S, ∀ h x, f u h x ≠ 0 → c u x = ζ h) (x : ∀ p, X p) (hx : mvPowerSeriesDvdDiagonal w f x ≠ 0) : InsertUnionCondition S c x := by
  obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
  have key : ∀ u ∈ S, c u (x u) = ζ h := fun u hu =>
    hf u hu h _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hh) u (mem_univ u))
  exact fun u hu v hvImpl => (key u hu).trans (key v hvImpl).symm

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem mul_identity_insert_union_condition [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M} {S S' : B → Finset P}
    {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (extInsertUnionCondition : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    mvPowerSeriesDvdDiagonal w (fun p h x => f p h x * adjoinEqTop (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      adjoinEqTop (∀ b, InsertUnionCondition (S' b) (c b) x) * mvPowerSeriesDvdDiagonal w f x := by
  simp only [mvPowerSeriesDvdDiagonal, mul_sum, prod_mul_distrib, prod_identity]
  refine sum_congr rfl fun h _ => ?_
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, InsertUnionCondition (S' b) (c b) x := by
    refine ⟨fun k b u hu v hvImpl => (k u b hu).trans (k v b hvImpl).symm, fun k p b hp => ?_⟩
    obtain ⟨u, hu⟩ := hS b
    exact (k b p hp u (extInsertUnionCondition b hu)).trans (hf b u hu h _ (prod_ne_zero_iff.1 h0 u (mem_univ u)))
  rw [propext_exacts_eq key]
  ring

theorem polynomial_identity_insert_union_condition [Fintype H] [Fintype B] (F : Flat) (y : P → EuclideanPlane) (w : H → ℚ) {f : ∀ p, H → X p → ℚ}
    (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M) (hS : ∀ b, (S b).Nonempty)
    (extInsertUnionCondition : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (labelledTensor (mvPowerSeriesDvdDiagonal w fun p h x => f p h x * adjoinEqTop (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (labelledTensor (mvPowerSeriesDvdDiagonal w f) y) + (∑ b, (sinInProof (y '' S' b) - sinInProof (y '' S b))) * Real.log (Fintype.card M) := by
  have h := polynomial_bound_insert_union_condition_convex_hull_perimeters F y (mvPowerSeriesDvdDiagonal w f) c hS extInsertUnionCondition (fun x hx b => exists_ne_zero_of_sum_ne_zero_key (hf b) x hx) univ
  simp only [mem_univ, forall_true_left] at h
  rwa [funext (mul_identity_insert_union_condition w hS extInsertUnionCondition hf)]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem value_ne_zero_insert_union_condition [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (extInsertUnionCondition : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (mvPowerSeriesDvdDiagonal w fun p h x => f p h x * adjoinEqTop (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) : mvPowerSeriesDvdDiagonal w f ≠ 0 := fun h =>
  h0 (funext fun x => by rw [mul_identity_insert_union_condition w hS extInsertUnionCondition hf, h]; simp)

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
