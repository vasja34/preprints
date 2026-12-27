-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.TypePerm

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory

section SetoidMembership
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem log_nonneg_pow_le_log (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logEquivPermRangeChainData T v := Real.log_natCast_nonneg _

theorem log_le_c_pow_le_log (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : logEquivPermRangeChainData T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [logEquivPermRangeChainData, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem log_bound_bool {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ logEquivPermRangeChainData T v :=
  log_bound_log_neg_mul_log (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end SetoidMembership

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

theorem exp_identity_pow_le_log (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem c_m_field_properties_pow_le_log (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (UniformDyadicSample I j) :=
  let ⟨r, i, ω, _⟩ := exists_cm_field_properties h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem log_bound_move_carrier (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl false) ≤ n * submoduleRatFunc I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := c_m_field_properties_pow_le_log hn h
  refine log_le_c_pow_le_log h (univ : Finset ((Fin n → UniformDyadicSample I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := eval_identity_identity_scalar_column_image hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, exp_identity_pow_le_log, exp_identity_pow_le_log, Real.exp_add, submoduleRatFunc]

private theorem log_le_add_pow_le_log (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, logLeFinrank (fun a => a) r = inlInrPadicTensorValuations τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl true) ≤ n * submoduleRatFunc I j + c := by
  obtain ⟨-, -, _⟩ := c_m_field_properties_pow_le_log hn h
  refine log_le_c_pow_le_log h ((univ : Finset (Fin n → UniformDyadicSample I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := eval_identity_identity_scalar_column_image hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, exp_identity_pow_le_log, Real.exp_add, submoduleRatFunc]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem log_le_neg_mul_log (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl true) ≤ n * submoduleRatFunc I j + n * ∑ r, Real.negMulLog (inlInrPadicTensorValuations τ r / n) := by
  classical
  exact log_le_add_pow_le_log hn h {r | logLeFinrank (fun a => a) r = inlInrPadicTensorValuations τ} (by simp)
    (exp_bound_log_neg_mul_log hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem log_bound_linarith (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl true) ≤ n * submoduleRatFunc I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := c_m_field_properties_pow_le_log hn h
  exact log_le_add_pow_le_log hn h univ (by simp) (exp_identity_pow_le_log ρ n).le

theorem mul_le_log_pow_le_log (h : moveCarrier s I E j n τ ≠ 0) : n * submoduleRatFunc I j ≤ logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := exists_cm_field_properties h
  have := log_bound_bool (T := moveCarrier s I E j n τ) (fun ω : Fin n → UniformDyadicSample I j => evalIdentityPostNode s E r i ω (.inl true))
    (fun _ _ e => (r_identity e).2) fun ω => ⟨_, ho.eval_identity_ne_zero_scalar_column_image ω, rfl⟩
  simpa [submoduleRatFunc] using this

theorem log_bound_pow_le_log (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) (e : E) :
    logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, inlInrCard τ c * logUnivUniformDyadicSamples (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := c_m_field_properties_pow_le_log hn h
  let lab : κ → Finset (OnePointZModCondition I j) := fun c => univ.image (UniformDyadicSample.lab (s.x c e))
  let W : Finset (Fin n → κ) := {i | logLeFinrank (fun a => a) i = inlInrCard τ}
  refine log_le_c_pow_le_log h (W.sigma fun i => Fintype.piFinset fun k => lab (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := eval_identity_identity_scalar_column_image hx
    refine ⟨⟨i, fun k => (ω k).lab (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.scalar_column_image, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have hlab (c : κ) : (#(lab c) : ℝ) = Real.exp (logUnivUniformDyadicSamples (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have htermImpl : ∀ i ∈ W, (#(Fintype.piFinset fun k => lab (i k)) : ℝ) =
        Real.exp (∑ c, inlInrCard τ c * logUnivUniformDyadicSamples (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => hlab (i k), ← Real.exp_sum,
        sum_identity_padic_tensor_valuations (fun a => a) i fun c => logUnivUniformDyadicSamples (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl htermImpl, sum_const, nsmul_eq_mul, Real.exp_add, ← exp_identity_pow_le_log]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem pow_identity_tag_condition (j : ℕ) : derivMemW j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem pow_bound_in_proof_pow_le_log (j : ℕ) : derivMemW j ^ 2 ≤ 2 := by
  rw [pow_identity_tag_condition]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem exp_bound_pow_le_log (j : ℕ) : derivMemW j ≤ 2 := by nlinarith [pow_bound_in_proof_pow_le_log j, value_pos_tag_condition j]

theorem pow_le_log_padic_tensor_valuations (I : Finset BinaryIndex) (j : ℕ) : submoduleRatFunc I j * derivMemW j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixAckData I)) := by
  have h : submoduleRatFunc I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) := by
    have := log_bound_log_neg_mul_log (Fintype.card_le_of_injective (fun ω : UniformDyadicSample I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [pow_identity_tag_condition]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
