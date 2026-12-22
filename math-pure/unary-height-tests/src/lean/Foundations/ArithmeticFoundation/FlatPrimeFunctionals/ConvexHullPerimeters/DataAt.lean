-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.TellSetoid

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (vleft)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem univ_iff [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : TellCondition Γ σ) (hσ' : TellCondition Γ σ') (ht : TellConditionTellSetoid Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ submodule_card_power_estimates ρ + submodule_card_power_estimates σ' ≤ submodule_card_power_estimates σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.cardLeFactorial g a) = hσ'.cardLeFactorial g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have homogeneousComponentMemMove : ∀ b : Quotient σ', ∃ g, hσ'.cardLeFactorial g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using homogeneousComponentMemMove
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.cardLeFactorial (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.cardLeFactorial (g p.1)⁻¹ p.2
  have hback : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← hback p, hp, hback]
    refine Prod.ext h1 (Subtype.ext ((hσ.cardLeFactorial (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1 : π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos : ∀ s : Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have : Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [submodule_card_power_estimates, submodule_card_power_estimates, submodule_card_power_estimates, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem setoid_eq_zero [Nonempty Ω] : submodule_card_power_estimates (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [submodule_card_power_estimates, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem integral_identity_identity_data_at (y : V → EuclideanPlane) (k : A → EuclideanPlane) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    integralIdentity (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = integralIdentity y D + integralIdentity k M := by
  rw [integralIdentity, integralIdentity, integralIdentity, ← add_identity_exists_flat (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def dataAt (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → EuclideanPlane) (k : A ⊕ C → EuclideanPlane) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem vleft_bound_data_at : vleft (k ∘ .inl) ≤ vleft k :=
  vleft_bound _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem data_at_bound_data_at [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : TellCondition Γ (s u))
    (hσ' : TellCondition Γ σ') (ht : TellConditionTellSetoid Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    polynomialElimPos G w (fun p => y p.1 + k p.2) (dataAt s B (s u)) + (vleft k - vleft (k ∘ .inl)) * submodule_card_power_estimates σ' ≤
      polynomialElimPos G w (fun p => y p.1 + k p.2) (dataAt s B σ') + (vleft k - vleft (k ∘ .inl)) * submodule_card_power_estimates (s u) := by
  classical
  obtain ⟨ρ, hρ, hLamBoundDataAt, hCStrictBoundDataAt⟩ := univ_iff hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let toLexIdentity : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have elimPos : toLexIdentity.Nonempty := univ_nonempty.map
  have tell := integral_identity_bound_tell_setoid G w (fun p => y p.1 + k p.2) (κ := dataAt s B σ') (σ := ρ) (hD.product elimPos)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : integralIdentity k toLexIdentity = vleft (k ∘ .inl) := by
      rw [vleft_eq_range, integralIdentity, Set.range_comp]
      simp [toLexIdentity]
    have hIntegralIdentityEqVleft : integralIdentity k univ = vleft k := by rw [vleft_eq_range, integralIdentity, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), integral_identity_identity_data_at y k hD elimPos,
      integral_identity_identity_data_at y k hD (elimPos.mono (subset_univ _)), hvol, hIntegralIdentityEqVleft] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have loc_post_node := inr_le G w (fun p => y p.1 + k p.2) (κ := setoid_tell_setoid (dataAt s B σ') (D ×ˢ univ) ρ)
      (κ' := dataAt s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left hCStrictBoundDataAt (sub_nonneg.2 (vleft_bound_data_at k))]
    rintro ⟨v, a | c⟩
    · exact setoid_bound_integral_identity ..
    by_cases hvImpl : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [setoid_identity_hv_impl _ _ (by simp [D, hvImpl, hvu])]
        simp only [dataAt, hvImpl, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact hLamBoundDataAt
      · refine (setoid_bound_integral_identity ..).trans ?_
        simp only [dataAt, hvImpl, ite_true, sup_eq_left.2 ((hnext v hvImpl).resolve_left hvu)]
        exact le_sup_left
    · simp [dataAt, hvImpl]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem data_at_bound [Nonempty Ω] [Nonempty A] (hs : ∀ v, TellCondition Γ (s v)) (ht : ∀ v ∈ B, TellConditionTellSetoid Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    polynomialElimPos G w (fun p => y p.1 + k p.2) (dataAt s B (s u)) ≤
      polynomialElimPos G w (fun p => y p.1 + k p.2) (dataAt s B ⊤) + (vleft k - vleft (k ∘ .inl)) * submodule_card_power_estimates (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | hNeInProof
  · have step := data_at_bound_data_at G w y k hu (hs u) setoid_in_proof_tell_setoid ((ht u hu).mono le_top) le_top
      fun v hvImpl => .inl (by simpa using filter_eq_empty_iff.1 h0 hvImpl)
    rwa [setoid_eq_zero, mul_zero, add_zero] at step
  · obtain ⟨u', hu', hminImpl⟩ := exists_min_image _ ξ hNeInProof
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := data_at_bound_data_at G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v hvImpl =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v hvImpl (hminImpl v (mem_filter.2 ⟨hvImpl, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
