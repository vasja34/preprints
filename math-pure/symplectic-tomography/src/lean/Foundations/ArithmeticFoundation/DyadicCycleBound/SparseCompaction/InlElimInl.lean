-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.AddGtCard

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma card_gt_exists_card_valuation_condition {B : Type} [Fintype B] {p : (BinaryVector T → ι ⊕ B → F) → Prop} {q : (BinaryVector T → ι → F) → Prop}
    (h : SubalgebraVal s fun x => adjoinEqTop (p x)) (f : (BinaryVector T → ι → F) → BinaryVector T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : SubalgebraVal (card B + s) fun x => adjoinEqTop (q x) :=
  submodule_arg (elim_gt_arg_tag h) le_rfl fun x => (submoduleSubmoduleGtSlotsIdle.sum_eq_count_p _ (e x)).symm

lemma add_gt_inl_elim_inl {p q : (BinaryVector T → ι → F) → Prop} (h : SubalgebraVal s fun x => adjoinEqTop (p x)) (h' : SubalgebraVal s' fun x => adjoinEqTop (q x)) :
    SubalgebraVal (s + s') fun x => adjoinEqTop (p x ∧ q x) := submodule_arg (matrix_identity_arg_tag h h') le_rfl fun _ => submodule_eq_mul _ _

lemma card_gt_inl_elim_inl {I : Type} [Fintype I] {p : I → (BinaryVector T → ι → F) → Prop} (h : ∀ i, SubalgebraVal s fun x => adjoinEqTop (p i x)) :
    SubalgebraVal (card I * s) fun x => adjoinEqTop (∀ i, p i x) := by
  have key : ∀ S : Finset I, SubalgebraVal (#S * s) fun x => adjoinEqTop (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact submodule_arg (matrix_in_proof_add_bound.loc (one_gt (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact submodule_arg (add_gt_inl_elim_inl (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def SubmoduleValuationConditionCondition (Kv : Type) (s : ℕ) (ValuationCondition : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  HasSubmoduleBound s fun x : (J ⊕ P) × (C ⊕ Kv) → F => adjoinEqTop (ValuationCondition (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = valuationStrictBound (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def ValuationConditionInlCondition (Kv : Type) (s : ℕ) (ValuationCondition : (BinaryVector T × J → C → F) → Prop)
    (Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × P)) : Prop :=
  SubalgebraVal s fun x : BinaryVector T → (J ⊕ P) × (C ⊕ Kv) → F => adjoinEqTop (ValuationCondition (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = valuationStrictBound (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma ValuationConditionInlCondition.mono {ValuationCondition : (BinaryVector T × J → C → F) → Prop} {Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × P)}
    (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ) (hs : s ≤ s') : ValuationConditionInlCondition Kv s' ValuationCondition Ψ := matrix_in_proof_add_bound.mono h hs

lemma SubmoduleValuationConditionCondition.add_gt_card {ValuationCondition : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : SubmoduleValuationConditionCondition Kv s ValuationCondition φ) (d : P → BinaryVector T) :
    ValuationConditionInlCondition Kv s (fun c => ∀ g, ValuationCondition fun a => c (g, a)) fun c => addGtCard d fun g => φ fun a => c (g, a) := by
  refine submodule_arg (prod_gt_arg_tag (submodule_gt_ring h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prod_identity, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine propext_exacts_eq (and_congr_right' ⟨fun H g p r => by rw [H, add_identity_add_gt_card], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, add_identity_add_gt_card]

def rangeEqD {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  valuationStrictBound (mvPolynomialEqT Ψ) (c · t) o

lemma ValuationConditionInlCondition.aeval_identity_inl_elim_inl [Fintype C] [Fintype Kv] {ValuationCondition : (BinaryVector T × J → C → F) → Prop} {zModInlElimInl : (BinaryVector T × J' → C → F) → Prop}
    {Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × (J' ⊕ P))}
    {toAffinePointGaussianRealDistConditionMono : (BinaryVector T × J' → C → F) → BinaryVector T × J' → Option (BinaryVector T × Q)} (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ) (h' : ValuationConditionInlCondition Kv s' zModInlElimInl toAffinePointGaussianRealDistConditionMono) :
    ValuationConditionInlCondition Kv (card J' * (card C + card Kv) + (s + s')) (fun c => ValuationCondition c ∧ zModInlElimInl (rangeEqD (Ψ c) c))
      fun c => aeval_identity_inl_elim_inl (Ψ c) (toAffinePointGaussianRealDistConditionMono (rangeEqD (Ψ c) c)) := by
  have h1 := arg_rel_gt (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => CompCondition.exists_arithmetic_abelian_heights _
  have h2 := arg_rel_gt (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => CompCondition.exists_arithmetic_abelian_heights _
  refine submodule_arg (card_gt_exists_card_valuation_condition (add_gt_inl_elim_inl h1 h2) (fun x g i => valuationStrictBound (mvPolynomialEqT (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), aeval_identity_identity_add_gt_card, aeval_identity_eq_inr]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => valuationStrictBound (mvPolynomialEqT (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (inl_identity_add_gt_card _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => inl_identity_add_gt_card .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
