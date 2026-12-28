-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open KroneckerMapTraceEnd

section recInProof
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ} {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem arithmetic_action_identity_arithmetic_action {x : ∀ l, X i l} (h0 : ∀ j l, j ≠ i → z ⟨j, l⟩ = none) (h : ∀ l, z ⟨i, l⟩ = some (x l)) :
    recInProof i T z = T x := by
  rw [recInProof, ite_eq_left h0, sum_eq_single x (fun x' _ hx' => ite_eq_right fun h' => hx' ?_) (by simp),
    ite_eq_left h]
  exact funext fun l => Option.some_injective _ ((h' l).symm.trans (h l))

theorem iff_ite_ne_right_iff_exists_ne_zero_of_sum_ne (h : recInProof i T z ≠ 0) (p : Σ i, L i) : z p ≠ none ↔ i = p.1 := by
  classical
  obtain ⟨h0, h1⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨j, l⟩ := p
  refine ⟨fun hz => by_contra fun hj => hz (h0 j l (Ne.symm hj)), ?_⟩
  rintro rfl
  rw [(ite_ne_right_iff.1 hx).1 l]
  exact Option.some_ne_none _
end recInProof

section compress
variable {A : Type} {n k : ℕ}

def OrderEmbOfFinCondition (P : Finset (Fin n)) (h : #P = k) (η : Fin n → Option A) (ξ : Fin k → A) : Prop :=
  (∀ i ∉ P, η i = none) ∧ ∀ j, η (P.orderEmbOfFin h j) = some (ξ j)

variable {P : Finset (Fin n)} {h : #P = k} {η η' : Fin n → Option A} {ξ finiteIndexInProof : Fin k → A}

theorem order_emb_of_fin_eq_i (h : #P = k) {i : Fin n} (hi : i ∈ P) : ∃ j, P.orderEmbOfFin h j = i :=
  (P.range_orderEmbOfFin h).ge hi

theorem OrderEmbOfFinCondition.iff_some_ne_none (hc : OrderEmbOfFinCondition P h η ξ) (i : Fin n) : η i ≠ none ↔ i ∈ P := by
  refine ⟨fun hi => by_contra fun hP => hi (hc.1 i hP), fun hi => ?_⟩
  obtain ⟨j, rfl⟩ := order_emb_of_fin_eq_i h hi
  rw [hc.2]
  exact Option.some_ne_none _

theorem OrderEmbOfFinCondition.hc_eq_prod_order_emb (hc : OrderEmbOfFinCondition P h η ξ) (hc' : OrderEmbOfFinCondition P h η' ξ) : η = η' := by
  funext i
  by_cases hi : i ∈ P
  · obtain ⟨j, rfl⟩ := order_emb_of_fin_eq_i h hi
    rw [hc.2, hc'.2]
  · rw [hc.1 i hi, hc'.1 i hi]

theorem OrderEmbOfFinCondition.some_injective_hc_eq (hc : OrderEmbOfFinCondition P h η ξ) (hc' : OrderEmbOfFinCondition P h η finiteIndexInProof) : ξ = finiteIndexInProof :=
  funext fun j => Option.some_injective _ ((hc.2 j).symm.trans (hc'.2 j))

theorem exists_extend_order_emb_of_fin (h : #P = k) (ξ : Fin k → A) : ∃ η, OrderEmbOfFinCondition P h η ξ :=
  ⟨Function.extend (P.orderEmbOfFin h) (fun j => some (ξ j)) fun _ => none,
    fun _ hi => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ P.orderEmbOfFin_mem h j),
    (P.orderEmbOfFin h).injective.extend_apply _ _⟩

theorem exists_ne_none_iff_exists_order_emb_of_fin (h : #P = k) (hη : ∀ i, η i ≠ none ↔ i ∈ P) : ∃ ξ, OrderEmbOfFinCondition P h η ξ := by
  choose ξ hξ using fun j => Option.ne_none_iff_exists'.1 ((hη _).2 (P.orderEmbOfFin_mem h j))
  exact ⟨ξ, fun i hi => not_not.1 fun h' => hi ((hη i).1 h'), hξ⟩

@[to_additive] theorem prod_order_emb {R : Type} [CommMonoid R] (h : #P = k) (g : Fin n → R) :
    ∏ i ∈ P, g i = ∏ j, g (P.orderEmbOfFin h j) := by
  conv_lhs => rw [← P.map_orderEmbOfFin_univ h]
  exact prod_map ..

theorem OrderEmbOfFinCondition.support_eq_height (hc : OrderEmbOfFinCondition P h η ξ) (w : A → ℝ) : ∑ i, (η i).elim 0 w = ∑ j, w (ξ j) := by
  rw [← sum_subset (subset_univ P) fun i _ hi => by rw [hc.1 i hi, Option.elim_none], sum_order_emb h]
  exact sum_congr rfl fun j _ => by rw [hc.2, Option.elim_some]
end compress

variable {M : Type} [Fintype M] {n : ℕ} (Y : M → KroneckerMapTraceEnd)

open Classical in
def ringHomBound (ω : Fin n → M) (m : M) : Finset (Fin n) := {i | ω i = m}

omit [Fintype M] in
theorem iff_order_emb_of_fin {ω : Fin n → M} {m : M} {i : Fin n} : i ∈ ringHomBound ω m ↔ ω i = m := by simp [ringHomBound]

variable {ω : Fin n → M} {k : M → ℕ} (h : ∀ m, #(ringHomBound ω m) = k m)
  {η : ∀ p : Σ m, (Y m).V, Fin n → Option ((Y p.1).X p.2)} {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, OrderEmbOfFinCondition (ringHomBound ω p.1) (h p.1) (η p) (ξ p))
include hc

theorem product_submodules_prod_fiberwise : ∏ i, recInProof (X := fun m => (Y m).X) (ω i) (Y (ω i)).T (fun p => η p i) =
    (productSubmodules fun m => pow (Y m) (k m)).T ξ := by
  classical
  rw [← prod_fiberwise univ ω]
  refine prod_congr rfl fun m _ => ?_
  refine (prod_order_emb (h m) _).trans (prod_congr rfl fun j _ => ?_)
  have hj : ω ((ringHomBound ω m).orderEmbOfFin (h m) j) = m := iff_order_emb_of_fin.1 (orderEmbOfFin_mem ..)
  rw [hj]
  exact arithmetic_action_identity_arithmetic_action (fun m' l hm' => (hc ⟨m', l⟩).1 _ fun hi => hm' ((iff_order_emb_of_fin.1 hi).symm.trans hj))
    fun l => (hc ⟨m, l⟩).2 j

theorem elim_eq_product_submodules : ∑ i, ((Y (ω i)).finsuppStrictBound + ∑ p : Σ m, (Y m).V, (η p i).elim 0 ((Y p.1).wt p.2)) =
    (productSubmodules fun m => pow (Y m) (k m)).supportLeUniv ξ := by
  rw [sum_add_distrib, sum_comm, sum_identity_padic_tensor_valuations (fun m => m) ω fun m => (Y m).finsuppStrictBound, add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun p _ => (hc p).support_eq_height _)
    (sum_congr rfl fun m _ => (mul_comm ..).trans (congrArg (fun r : ℕ => r * (Y m).finsuppStrictBound) (h m)))

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
