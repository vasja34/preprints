-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ValuationConditionGt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {O P Q G J J' : Type}

abbrev valuationStrictBound [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := existsMatrixFull (fun _ => 1) φ v (some p)

def PlaceConditionAddGtCard (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma sum_identity_add_gt_card (φ : O → Option P) (v : O → F) (p : P) : valuationStrictBound φ v p = ∑ o, adjoinEqTop (φ o = some p) * v o := by
  simp [valuationStrictBound, existsMatrixFull]

lemma sum_eq_single_zero_mul_eq (h : PlaceConditionAddGtCard φ) {o : O} (e : φ o = some p) : valuationStrictBound φ v p = v o := by
  rw [sum_identity_add_gt_card, Fintype.sum_eq_single o fun o' n => by rw [value_eq_zero_convex_hull_perimeters fun e' => n (h _ _ _ e' e), zero_mul]]
  simp [e]

lemma value_eq_zero_add_gt_card (e : ∀ o, φ o ≠ some p) : valuationStrictBound φ v p = 0 := by
  rw [sum_identity_add_gt_card]; exact sum_eq_zero fun o _ => by rw [value_eq_zero_convex_hull_perimeters (e o), zero_mul]

lemma exists_zero_ne_one (e : valuationStrictBound φ v p = 1) : ∃ o, φ o = some p := by
  by_contra h
  rw [value_eq_zero_add_gt_card fun o e => h ⟨o, e⟩] at e
  exact zero_ne_one e

lemma sum_identity_eq_add_gt_card {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : valuationStrictBound φ v p = valuationStrictBound φ' v q := by
  simp only [sum_identity_add_gt_card, e]

lemma bind_identity_add_gt_card [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    valuationStrictBound ψ (valuationStrictBound φ v) q = valuationStrictBound (fun o => (φ o).bind ψ) v q := by
  simp only [sum_identity_add_gt_card, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  cases h : φ o with
  | none => simp
  | some p => simp [indep_in_proof_tactic_sign_type]
end

def mvPolynomialEqT (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma inl_iff_add_gt_card {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : mvPolynomialEqT Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold mvPolynomialEqT
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma PlaceConditionAddGtCard.mv_polynomial_eq_t {Ψ : O → Option (G × (J ⊕ P))} (h : PlaceConditionAddGtCard Ψ) : PlaceConditionAddGtCard (mvPolynomialEqT Ψ) := fun a b p e e' =>
  h a b _ (inl_iff_add_gt_card.1 e) (inl_iff_add_gt_card.1 e')

def aeval_identity_inl_elim_inl (Ψ : O → Option (G × (J ⊕ P))) (toAffinePointGaussianRealDistConditionMono : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (toAffinePointGaussianRealDistConditionMono (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {toAffinePointGaussianRealDistConditionMono : G × J → Option (G × Q)} {o : O} {g : G}

lemma aeval_identity_iff_bind {q : Q} : aeval_identity_inl_elim_inl Ψ toAffinePointGaussianRealDistConditionMono o = some (g, .inl q) ↔ (mvPolynomialEqT Ψ o).bind toAffinePointGaussianRealDistConditionMono = some (g, q) := by
  unfold aeval_identity_inl_elim_inl mvPolynomialEqT
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma aeval_identity_iff_inr {j : P} : aeval_identity_inl_elim_inl Ψ toAffinePointGaussianRealDistConditionMono o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold aeval_identity_inl_elim_inl
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma PlaceConditionAddGtCard.aeval_identity_inl_elim_inl (h : PlaceConditionAddGtCard Ψ) (h' : PlaceConditionAddGtCard toAffinePointGaussianRealDistConditionMono) : PlaceConditionAddGtCard (aeval_identity_inl_elim_inl Ψ toAffinePointGaussianRealDistConditionMono) := by
  rintro a b ⟨g, q | j⟩ e e'
  · obtain ⟨p, e1, e2⟩ := Option.bind_eq_some_iff.1 (aeval_identity_iff_bind.1 e)
    obtain ⟨p', e3Impl, e4⟩ := Option.bind_eq_some_iff.1 (aeval_identity_iff_bind.1 e')
    obtain rfl := h' _ _ _ e2 e4
    exact h.mv_polynomial_eq_t _ _ _ e1 e3Impl
  · exact h _ _ _ (aeval_identity_iff_inr.1 e) (aeval_identity_iff_inr.1 e')

lemma aeval_identity_ne_none (h : Ψ o ≠ none) (h' : ∀ p, mvPolynomialEqT Ψ o = some p → toAffinePointGaussianRealDistConditionMono p ≠ none) : aeval_identity_inl_elim_inl Ψ toAffinePointGaussianRealDistConditionMono o ≠ none := by
  unfold aeval_identity_inl_elim_inl
  rcases e : Ψ o with _ | ⟨g, s | s⟩
  · exact absurd e h
  · simpa using h' (g, s) (inl_iff_add_gt_card.2 e)
  · simp

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma aeval_identity_identity_add_gt_card (q : Q) : valuationStrictBound (aeval_identity_inl_elim_inl Ψ toAffinePointGaussianRealDistConditionMono) v (g, .inl q) = valuationStrictBound toAffinePointGaussianRealDistConditionMono (valuationStrictBound (mvPolynomialEqT Ψ) v) (g, q) := by
  rw [bind_identity_add_gt_card]; exact sum_identity_eq_add_gt_card fun _ => aeval_identity_iff_bind
lemma aeval_identity_eq_inr (j : P) : valuationStrictBound (aeval_identity_inl_elim_inl Ψ toAffinePointGaussianRealDistConditionMono) v (g, .inr j) = valuationStrictBound Ψ v (g, .inr j) := sum_identity_eq_add_gt_card fun _ => aeval_identity_iff_inr
lemma inl_identity_add_gt_card (p : G × J) : valuationStrictBound (mvPolynomialEqT Ψ) v p = valuationStrictBound Ψ v (p.1, .inl p.2) := sum_identity_eq_add_gt_card fun _ => inl_iff_add_gt_card
end

def addGtCard {T : ℕ} (d : P → BinaryVector T) (φ : BinaryVector T → J → Option P) (o : BinaryVector T × J) : Option (BinaryVector T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → BinaryVector T} {φ : BinaryVector T → J → Option P}
lemma lattice_eq_period_pair {o : BinaryVector T × J} {p : BinaryVector T × P} : addGtCard d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold addGtCard
  cases φ o.1 o.2 with
  | none => simp
  | some s => simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]; grind

lemma PlaceConditionAddGtCard.add_gt_card (h : ∀ g, PlaceConditionAddGtCard (φ g)) : PlaceConditionAddGtCard (addGtCard d φ) := by
  rintro ⟨g, a⟩ ⟨g', b⟩ p e e'
  obtain ⟨e1, e2⟩ := lattice_eq_period_pair.1 e
  obtain ⟨e3Impl, e4⟩ := lattice_eq_period_pair.1 e'
  obtain rfl : g = g' := add_right_cancel (e2.trans e4.symm)
  exact congrArg _ (h g a b _ e1 e3Impl)

lemma add_identity_add_gt_card [Fintype J] (v : BinaryVector T × J → F) (g : BinaryVector T) (p : P) :
    valuationStrictBound (addGtCard d φ) v (g + d p, p) = valuationStrictBound (φ g) (fun a => v (g, a)) p := by
  simp only [sum_identity_add_gt_card, lattice_eq_period_pair, Fintype.sum_prod_type, add_left_inj]
  rw [Fintype.sum_eq_single g fun g' n => by simp [n]]
  simp
end

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
