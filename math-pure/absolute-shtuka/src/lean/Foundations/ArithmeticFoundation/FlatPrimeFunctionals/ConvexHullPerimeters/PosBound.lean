-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ReduceOrder

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R : Set EuclideanPlane} {G : ℝ} {F : Flat} {ψ : FamNodeData R B G}

theorem range_identity_equivalence_loc (F : Flat) (y : A → EuclideanPlane) : F.g y = sinInProof (Set.range y) := by
  rw [← vleft_eq_range]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [TensorValuation.g, F.const _ _ fun u => hA.elim u, zero_div, Subsingleton.elim y fun _ => 0, vleft_eq_zero]
  · exact F.vleft_identity y

theorem pos_bound_convex_hull_perimeters (ψ : FamNodeData R B G) (b : B) {pos : A → R} {pos' : A' → R} (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  choose f hf using fun a => h ⟨a, rfl⟩
  have := ψ.pos_bound_decidable_eq b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this

section
variable (hG : 0 < G) (h : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id)
include hG h

private theorem pos_bound_private [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (sinInProof (Subtype.val '' insert q (Set.range pos)) - sinInProof (Subtype.val '' Set.range pos)) := by
  have ht := ψ.elim_le_pos hG (F := F.toTensorValuation.comapSubmodule Subtype.val) (fun T y => h T y) b pos q
  have hr : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) := by
    ext p
    simp [Option.exists, eq_comm]
  rw [TensorValuation.comap_submodule_identity_label_space_geometry, TensorValuation.comap_submodule_identity_label_space_geometry, range_identity_equivalence_loc, range_identity_equivalence_loc, Set.range_comp, Set.range_comp, hr] at ht
  exact (pos_bound_convex_hull_perimeters ψ b (hp.trans hr.ge)).trans ht

private theorem range_le_pos [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' + (sinInProof (Subtype.val '' (Set.range pos' ∪ Z)) - sinInProof (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using pos_bound_convex_hull_perimeters ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let elimPosPosBound : A' ⊕ Z → R := Sum.elim pos' Subtype.val
    have hr : Set.range elimPosPosBound = Set.range pos' ∪ Z := by
      rw [Set.Sum.elim_range, Subtype.range_val]
    rw [coe_insert, Set.union_insert] at hp ⊢
    have h1 := pos_bound_private hG h b elimPosPosBound q (hr ▸ hp)
    have h2 := ih _ elimPosPosBound hr.le
    rw [hr] at h1
    linarith

theorem pos_bound_nonempty [Nonempty A'] (b : B) {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) (pos : A → R)
    (hp : ∀ a, (pos a : EuclideanPlane) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : EuclideanPlane) ∈ K) :
    ψ.I b pos ≤ sinInProof K + (ψ.I b pos' - sinInProof (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h1 := range_le_pos hG h b pos' (univ.image pos) A pos (by simp)
  have h2 : sinInProof (Subtype.val '' (Set.range pos' ∪ (univ.image pos : Finset R))) ≤ sinInProof K := by
    refine eq_empty_or_nonempty_value_nonneg_le ?_ hK
    rintro _ ⟨p, ⟨a, rfl⟩ | hp₀, rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith

theorem pos_bound_pos' (b : B) (pos pos' : A → R) {δ : ℝ} (hd : ∀ a, dist (pos a : EuclideanPlane) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have hm := ψ.pos_bound_reduce_order hG (F := F.toTensorValuation.comapSubmodule Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist, dist_comm]
  exact hd a
end

end ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
