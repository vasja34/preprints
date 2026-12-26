-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.IntegralIdentity

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework



variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem comap_identity_identity_labelled_tensors [∀ v, DecidableEq (X v)] {A : Type} [Fintype A] [DecidableEq A] (u q : V) (h : u ≠ q)
    (a₀ : A) : ∃ B : ∀ v, X v × A → (X v × A) × A → Bool,
      (∀ v, v ≠ u → v ≠ q → ∀ a b, B v a b = decide (b = ((a.1, a₀), a₀))) ∧
      ∀ G : A → (∀ v, X v) → ℚ,
        comapIdentityProdConstOneEmpty q G = applyTensorMaps (fun v a b => if B v a b then 1 else 0) (tensorKroneckerProduct (comapIdentityProdConstOneEmpty u G) (equalityTensor (A := A) {u, q})) := by
  refine ⟨fun v a b => decide (b.1.1 = a.1 ∧ if v = u then b.1.2 = b.2 else
    b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀), fun v hu hq a b => ?_, fun G => funext fun z => ?_⟩
  · simp [hu, hq, Prod.ext_iff, and_assoc]
  rw [prod_identity_integral_identity _ _ z fun v =>
    (((z v).1, if v = u then (z q).2 else a₀), if v = u ∨ v = q then (z q).2 else a₀)]
  · rw [prod_eq_one, one_mul]
    · simp [tensorKroneckerProduct, comapIdentityProdConstOneEmpty, equalityTensor]
    · intro v _
      by_cases hu : v = u
      · simp [hu]
      · by_cases hq : v = q
        · subst hq
          simp [hu]
        · simp [hu, hq]
  · intro w hw hNeInProof
    have hShiftIdentityComapIdentityIdentity : (w u).2 = (w q).2 := by
      by_contra hc
      exact hNeInProof (by simp [tensorKroneckerProduct, equalityTensor, hc])
    have hq : (w q).2 = (z q).2 := by
      have := hw q
      simp [h.symm] at this
      exact this.2.2
    funext v
    have hvImpl := hw v
    by_cases hu : v = u
    · subst hu
      simp at hvImpl
      simp [Prod.ext_iff, hvImpl.1, hvImpl.2, hShiftIdentityComapIdentityIdentity, hq]
    · by_cases hq' : v = q
      · subst hq'
        simp [hu] at hvImpl
        simp [Prod.ext_iff, hu, hvImpl]
      · simp [hu, hq'] at hvImpl
        simp [Prod.ext_iff, hu, hq', hvImpl]

end ArithmeticProofFramework
