-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.TypePerm

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

abbrev hiInProof (s : FilteredColumnSystem BinaryIndex ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem icc_le_exp {M : ℝ} (hM0Impl : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, GroundNumberFieldConditionScalarColumnImage s τ r i) → ∑ i ∈ U, ∏ k, hiInProof s (r k) (i k) ≤ M)
    (a : Fin n → MoveCarrierLocal ρ κ I j) (W : Finset (MoveCarrier E → Fin n → MoveCarrierLocal ρ κ I j)) (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(moveCarrier s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h : ∀ x ∈ W, moveCarrier s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, hNeInProof⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := eval_identity_identity_scalar_column_image hNeInProof
  let U : Finset (Fin n → κ) := {i | GroundNumberFieldConditionScalarColumnImage s τ r i}
  have hU (i) (hi : i ∈ U) : GroundNumberFieldConditionScalarColumnImage s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(moveCarrier s I E j n τ x : ℝ)|
      ≤ ∑ x ∈ U.image fun i => evalIdentityPostNode s E r i ω, |(moveCarrier s I E j n τ x : ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := eval_identity_identity_scalar_column_image (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := r_identity ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, hiInProof s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (i_identity_type_perm (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).eval_identity_eq_prod, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU

theorem inl_le_exp_hi_sum_filter_ne_zero (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), GroundNumberFieldConditionScalarColumnImage s τ r₀ i₀ ∧ ∀ (a : Fin n → MoveCarrierLocal ρ κ I j)
      (W : Finset (MoveCarrier E → Fin n → MoveCarrierLocal ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(moveCarrier s I E j n τ x : ℝ)| ≤
        Real.exp (logNegMulLogPadicTensorValuations (hiInProof s) n (valuationLtOneMatrix r₀ i₀) + Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := exists_cm_field_properties h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => GroundNumberFieldConditionScalarColumnImage s τ p.1 p.2)
    (fun p => logNegMulLogPadicTensorValuations (hiInProof s) n (valuationLtOneMatrix p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, icc_le_exp (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine sum_le_card_log_neg_mul_log r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (sum_le_exp_log_neg_mul_log (hiInProof s) hn r (valuationLtOneMatrix r i) _ (fun i' hi' => (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
