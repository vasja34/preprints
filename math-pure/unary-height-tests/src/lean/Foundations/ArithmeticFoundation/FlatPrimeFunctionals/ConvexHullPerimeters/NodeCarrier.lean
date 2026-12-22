-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ReduceOrder
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.EquivPermRangeChainData

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FiniteZeroMemFintypeSumTheory
open Flat (vleft)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Classical in
theorem subalgebra_identity_private (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    subalgebraEquivPermRangeChainData T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [subalgebraEquivPermRangeChainData, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

def subalgebraNodeCarrier (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ := subalgebraEquivPermRangeChainData T A fun p => x (h p) p.1

theorem subalgebra_ne_zero [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : subalgebraNodeCarrier h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [subalgebraNodeCarrier, subalgebra_identity_private T (Classical.arbitrary A)] using hx

theorem polynomial_bound_node_carrier {Q : Type} (F : TensorValuation Q) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (labelledTensor (subalgebraEquivPermRangeChainData T A) (y ∘ h)) ≤ F.val (labelledTensor (subalgebraNodeCarrier h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ : ∀ p v, ∃ s : A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp : ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.finrank_bound (IsRationalTensorRestriction.intermediate_field_gt (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz : ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (subalgebraEquivPermRangeChainData T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, subalgebra_identity_private T a₀]
    refine ite_eq_right fun hallImpl => hz fun p v a ha => ?_
    have h1 := hallImpl v a
    have h2 := hallImpl v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm

open Pointwise in
theorem sum_identity_node_carrier {K : B → Set EuclideanPlane} (hK : ∀ b, (K b).Finite) (hNeInProof : ∀ b, (K b).Nonempty) (s : Finset B) :
    sinInProof (∑ b ∈ s, K b) = ∑ b ∈ s, sinInProof (K b) := by
  classical
  have hsum : ∀ s : Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, hNeInProof b⟩
  induction s using Finset.induction_on with
  | empty => exact value_eq_zero_exists_flat 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, add_identity_exists_flat (hK b).isBounded (hsum s).1.isBounded (hNeInProof b) (hsum s).2, ih]

abbrev NodeCarrier (node : A → B) : Type := ∀ b, {a // node a = b}

theorem node_carrier_node {node : A → B} (hn : Function.Surjective node) : Nonempty (NodeCarrier node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩

open Pointwise in
theorem vleft_eq_reduce_order [Fintype A] [Fintype B] [DecidableEq B] {node : A → B} (hn : Function.Surjective node)
    (pos : A → EuclideanPlane) : vleft (fun a : NodeCarrier node => ∑ b, pos (a b)) = ∑ b, sinInProof (reduceOrder node pos b) := by
  rw [vleft_eq_range, ← sum_identity_node_carrier (K := reduceOrder node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg sinInProof (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩

theorem polynomial_in_proof_node_carrier (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node) (y : P → EuclideanPlane)
    (pos : A → EuclideanPlane) (b : B) :
    G.val (labelledTensor (equalityTensor (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      sinInProof (reduceOrder node pos b) * Real.log (Fintype.card M) := by
  have : Nonempty (({a | node a = b} : Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.log_card_label_space_geometry, G.vleft_identity, vleft_eq_range]
  congr 2
  ext p
  simp [reduceOrder]

theorem card_le_polynomial (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ) (y : ι → V → EuclideanPlane)
    (o : ι → EuclideanPlane) (algebraMapAddApply : V → EuclideanPlane) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • algebraMapAddApply v) :
    Fintype.card ι * G.val (labelledTensor T algebraMapAddApply) ≤ ∑ i, G.val (labelledTensor T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.polynomial_gt T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have spanUnivLogLePow : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (fun v => y i v + -o i) = algebraMapAddApply := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have htrImpl : ∀ i, G.val (labelledTensor T fun v => y i v + -o i) = G.val (labelledTensor T (y i)) := fun i =>
    G.eval_identity_flat_hg (labelledTensor T (y i)) _
  simp only [spanUnivLogLePow, htrImpl, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h

end ArithmeticProofFramework.FlatRealization.FiniteZeroMemFintypeSumTheory
