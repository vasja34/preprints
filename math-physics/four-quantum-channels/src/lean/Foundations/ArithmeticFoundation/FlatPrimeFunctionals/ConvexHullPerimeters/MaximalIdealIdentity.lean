-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.EquivPermRangeChainData
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.InlInrLog

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (vleft)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section subalgebraEquivPermRangeChainData
variable {A : Type} [Fintype A]

open Classical in
private theorem subalgebra_identity_private (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    subalgebraEquivPermRangeChainData T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [subalgebraEquivPermRangeChainData, sum_eq_single fun v => z (v, a₀)]
  · exact SetoidSubsetConvexHullTheory.hq_eq Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem subalgebra_ne_zero_maximal_ideal_identity [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : subalgebraEquivPermRangeChainData T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [subalgebra_identity_private T (Classical.arbitrary A)] using hx

private theorem subalgebra_identity_maximal_ideal_identity [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    subalgebraEquivPermRangeChainData (tensorKroneckerProduct S T) A = tensorKroneckerProduct (subalgebraEquivPermRangeChainData S A) (subalgebraEquivPermRangeChainData T A) := by
  funext z
  simp only [tensorKroneckerProduct, subalgebra_identity_private _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact SetoidSubsetConvexHullTheory.hq_eq ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem subalgebra_identity_convex_hull_perimeters [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : subalgebraEquivPermRangeChainData (tensorPower n T) A = tensorPower n (subalgebraEquivPermRangeChainData T A) := by
  funext z
  simp only [tensorPower, subalgebra_identity_private _ (Classical.arbitrary A), prod_ite_zero]
  exact SetoidSubsetConvexHullTheory.hq_eq ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end subalgebraEquivPermRangeChainData

private theorem prod_identity_maximal_ideal_identity {ι : Type} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {q : Prop}
    {_ : Decidable q} (h : (∀ i, p i) ↔ q) : (∏ i, if p i then (1 : ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (SetoidSubsetConvexHullTheory.hq_eq h)

theorem PolynomialVleftCondition.kronecker_map_eq_trace {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : PolynomialVleftCondition G S y c) (h' : PolynomialVleftCondition G T y c') : PolynomialVleftCondition G (tensorKroneckerProduct S T) y (c + c') := by
  intro A _ _ _ k
  rw [subalgebra_identity_maximal_ideal_identity, G.mul _ _ _ hS hT, G.mul _ _ _ (subalgebra_ne_zero_maximal_ideal_identity hS) (subalgebra_ne_zero_maximal_ideal_identity hT)]
  linarith [h A k, h' A k]

theorem PolynomialVleftCondition.finrank_eq_submodule {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c : ℝ} (hT : T ≠ 0) (h : PolynomialVleftCondition G T y c)
    (n : ℕ) : PolynomialVleftCondition G (tensorPower n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [subalgebra_identity_convex_hull_perimeters, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

set_option maxHeartbeats 600000 in
theorem log_card_maximal_ideal_identity (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → EuclideanPlane) :
    PolynomialVleftCondition G (equalityTensor (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if hvImpl : v ∈ S then none else some ⟨v, mem_compl.2 hvImpl⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases hvImpl : v ∈ S <;> simp [D, idx, hvImpl, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ hvImpl)
  have block : ∀ i, G.val (labelledTensor (equalityTensor (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (SetoidSubsetConvexHullTheory.integralIdentity y (D i) + vleft k) * Real.log (Fintype.card M) := fun i => by
    rw [G.log_card_label_space_geometry, SetoidSubsetConvexHullTheory.integral_identity_identity_tell_setoid G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      SetoidSubsetConvexHullTheory.integral_identity_identity_data_at y k (hD i) univ_nonempty, vleft_eq_range, ← Set.image_univ, ← coe_univ]
    rfl
  have res : IsRationalTensorRestriction (integralInProof (X := fun _ _ => M) fun i => equalityTensor (A := M) (D i ×ˢ (univ : Finset A)))
      (subalgebraEquivPermRangeChainData (equalityTensor (A := M) S) A) := IsRationalTensorRestriction.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [integralInProof, subalgebra_identity_private _ a₀, equalityTensor, ← ite_and]
    refine @prod_identity_maximal_ideal_identity _ _ (fun i => ∀ u ∈ D i ×ˢ (univ : Finset A), ∀ v ∈ D i ×ˢ (univ : Finset A), z u i = z v i)
      (fun i => @Finset.decidableDforallFinset _ _ _ (fun _ _ => Finset.decidableDforallFinset)) _ _ ?_
    refine ⟨fun h => ⟨fun v a => ?_, fun u hu v hvImpl => ?_⟩, fun h i p hp p' hp' => ?_⟩
    · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
    · rw [(hidx none u).1 hu, (hidx none v).1 hvImpl]
      exact h none _ (by simpa) _ (by simpa)
    · have hi := (hidx i _).1 (mem_product.1 hp).1
      have hi' := (hidx i _).1 (mem_product.1 hp').1
      have h1 := h.1 p.1 p.2
      have h2 := h.1 p'.1 p'.2
      rw [hi] at h1
      rw [hi'] at h2
      rw [h1, h2]
      rcases i with _ | u
      · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
      · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
  refine le_trans (le_of_eq ?_) (G.finrank_bound res _)
  have hnInProof : ∀ v, SetoidSubsetConvexHullTheory.integralIdentity y {v} = 0 := fun v => by rw [SetoidSubsetConvexHullTheory.integralIdentity, coe_singleton, Set.image_singleton, value_eq_zero_exists_flat]
  rw [G.integral_in_proof _ fun i => ne_iff_arbitrary _, G.log_card_label_space_geometry, SetoidSubsetConvexHullTheory.integral_identity_identity_tell_setoid G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, hnInProof, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem PolynomialVleftCondition.cast_succ_eq_last {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : PolynomialVleftCondition G S y c ↔ PolynomialVleftCondition G T y c := by
  classical
  have base := G.congr ⟨MaxCondition.cast_succ_eq_last e he h h0, MaxCondition.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, subalgebraEquivPermRangeChainData S A (fun p => e p.1 (z p)) = subalgebraEquivPermRangeChainData T A z := fun z => by
    simp only [subalgebra_identity_private _ a₀, h]
    exact SetoidSubsetConvexHullTheory.hq_eq (forall₂_congr fun v _ => (he v).eq_iff)
  have h0Impl : ∀ z, subalgebraEquivPermRangeChainData S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [subalgebra_identity_private _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have maximalIdealIdentity : ProtectedCondition (subalgebraEquivPermRangeChainData S A) (subalgebraEquivPermRangeChainData T A) := ⟨MaxCondition.cast_succ_eq_last (fun p : V × A => e p.1) (fun p => he p.1) h' h0Impl,
    MaxCondition.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr maximalIdealIdentity]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem EquivPermRangeChainData.polynomial_le_inl (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ L)) ≤ (L - 1) * logEquivPermRangeChainData T (.inl true) + logEquivPermRangeChainData T (.inl false) + ioiLog T ξ +
      logEquivPermRangeChainData T (.inl false) * Y ^ 2 / 4 := SetoidSubsetConvexHullTheory.polynomial_le_log_inl_inr_log h G hL

theorem EquivPermRangeChainData.maximal_ideal_identity (h : EquivPermRangeChainData T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (inlMaximalIdealIdentity : logEquivPermRangeChainData T (.inl false) ≤ logEquivPermRangeChainData T (.inl true) + δ) (hQ : ∀ s, logEquivPermRangeChainData T (.inl s) * Y ^ 2 ≤ Q) :
    SecNilIsNilpotentSecData T (inlInrEquivPermRangeChainData ξ L) (L * logEquivPermRangeChainData T (.inl true) + ioiLog T ξ - D)
      (logEquivPermRangeChainData T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => SetoidSubsetConvexHullTheory.inl_inr_log h G hL inlMaximalIdealIdentity hQ hf hD hδ
end chain

end ArithmeticProofFramework.FlatRealization
