-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.PostNode

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B V : Type} {D : NodePosSigmaData B}

def xIdentityIsBoundedRangeCons (D : NodePosSigmaData B) : Q D → EuclideanPlane := Sum.elim D.pos (Sum.elim (fun j => D.pos (D.submatrixEqMul j)) D.normEqCastGt)

open Classical in
def inrIsBoundedRangeCons (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inl_not_mem_inr (v : V) : (Sum.inl v : V ⊕ Q D) ∉ inrIsBoundedRangeCons V r := by simp [inrIsBoundedRangeCons]
@[simp] theorem inr_iff {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ inrIsBoundedRangeCons V r ↔ r q := by simp [inrIsBoundedRangeCons]

theorem inr_inclusion (h : ∀ q, r q → r' q) : inrIsBoundedRangeCons V r ⊆ inrIsBoundedRangeCons V r' := by
  rintro (v | q) hp
  · exact absurd hp (inl_not_mem_inr v)
  · exact inr_iff.2 (h q (inr_iff.1 hp))

theorem inr_eq_x_identity (y : V → EuclideanPlane) : D.elimPosSignElimination y '' (inrIsBoundedRangeCons V r : Finset _) = xIdentityIsBoundedRangeCons D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (inl_not_mem_inr v)
    · exact ⟨q, inr_iff.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, inr_iff.2 hq, rfl⟩

theorem bornology_is_bounded (r : Q D → Prop) : Bornology.IsBounded (xIdentityIsBoundedRangeCons D '' {q | r q}) := (Set.toFinite _).isBounded

theorem bornology_is_bounded_is_bounded_range_cons (b : B) : Bornology.IsBounded (D.valuationIdentityLength b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded

theorem x_identity_identity (b : B) : xIdentityIsBoundedRangeCons D '' {q | q.isLeft ∧ mulEqZero D q = b} = D.valuationIdentityLength b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem x_identity_identity_is_bounded_range_cons (j : D.J) : sinInProof (xIdentityIsBoundedRangeCons D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.lengthInProof j := by
  rw [NodePosSigmaData.lengthInProof, ← vleft_eq_dist, vleft_eq_range]
  congr 1
  rw [show {q : Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl

theorem x_identity_eq_zero (q₀ : Q D) : sinInProof (xIdentityIsBoundedRangeCons D '' {q | q = q₀}) = 0 := by
  rw [show {q : Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, value_eq_zero_exists_flat]

theorem x_identity_le_pos [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) (i : D.C) :
    sinInProof (xIdentityIsBoundedRangeCons D '' {q | elimPostNode D q = some i}) ≤ sinInProof (D.pos '' {a | D.optionInProof a = some i}) := by
  refine eq_empty_or_nonempty_value_nonneg_le ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.submatrixEqMul j, (hD.hOptionIdentity j).trans hq, rfl⟩
  · exact nomatch hq

theorem x_identity_bound [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) {b : B} (h : ∀ q, r q → mulEqZero D q = b) :
    sinInProof (xIdentityIsBoundedRangeCons D '' {q | r q}) ≤ sinInProof (D.valuationIdentityLength b) := by
  rw [← convex_hull_identity (bornology_is_bounded_is_bounded_range_cons b)]
  refine eq_empty_or_nonempty_value_nonneg_le ?_ (isBounded_convexHull.2 (bornology_is_bounded_is_bounded_range_cons b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.submatrixEqMul j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.r_membership j

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
