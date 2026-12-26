-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.ExpLen

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open AccSumPowTheory

namespace Liouville

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]

abbrev ExpLenCarrier (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) : Type :=
  Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊

noncomputable def lenLenIntegral (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℕ) (ρ : ι → ℝ) :
    (∀ p, Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i)) → ℚ :=
  sumMemSubmodule (X := fun i p => (Fin a → A i p) × ExpLenCarrier E len (ρ i)) fun i => tensorKroneckerProduct (tensorPower a (ℓ i)) (expLen E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem integral_len (h : ∀ i, Integral (ℓ i)) : Integral (lenLenIntegral E len ℓ a ρ) :=
  Integral.sum_mem_submodule fun i => ((h i).finrank_eq_submodule a).kronecker_map_eq_trace integral_exp_len

theorem len_ne_zero [Nonempty Λ] (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) : lenLenIntegral E len ℓ a ρ ≠ 0 :=
  (MaxCondition.sub_in_proof_of_isomorphic _ i).finrank_bound.lam_ne_zero (value_ne_zero_of_isomorphic (value_ne_zero_node_gt_add h a) (exp_len_ne_zero hE))

theorem len_le_exp [Nonempty Λ] (z) : |(lenLenIntegral E len ℓ a ρ z : ℝ)| ≤ Real.exp ((∑ i, expLeY (ℓ i)) * a) := by
  by_cases hz : lenLenIntegral E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]
    exact (Real.exp_pos _).le
  obtain ⟨i, x, rfl⟩ := exists_sum_identity_sum_apply hz
  rw [lenLenIntegral, sum_identity_sum_apply_gt, tensorKroneckerProduct, Rat.cast_mul, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (exp_len_le_one _)).trans ?_
  refine ((single_le_sum_abs_nonneg_le _ _).trans (exp_bound_approx a (ℓ i))).trans ?_
  gcongr
  exact single_le_sum (f := fun i => expLeY (ℓ i)) (fun i _ => value_nonneg_approx _) (mem_univ i)

omit [DecidableEq ι] in
theorem len_le_card {l₀ Γ : ℝ} (hl₀ : 0 < l₀) (hlen : ∀ e ∈ E, l₀ ≤ len e) (hΓ : 0 ≤ Γ)
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) (p : Λ) :
    Real.log (Fintype.card (Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i))) ≤
      Fintype.card ι + ((∑ i, (Fintype.card (A i p) : ℝ)) * a + (Real.log #E + Γ / l₀ + 1)) := by
  set c : ℝ := ∑ i, (Fintype.card (A i p) : ℝ)
  have hc : 0 ≤ c := by positivity
  have hE : 0 ≤ Real.log #E := Real.log_natCast_nonneg _
  have htermImpl : ∀ i, (Fintype.card ((Fin a → A i p) × ExpLenCarrier E len (ρ i)) : ℝ) ≤
      Real.exp (c * a + (Real.log #E + Γ / l₀ + 1)) := fun i => by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Real.exp_add]
    refine mul_le_mul ((pow_le_exp_sub_protected (Nat.cast_nonneg _) a).trans ?_) ((Real.le_exp_log _).trans ?_)
      (by positivity) (by positivity)
    · gcongr
      exact single_le_sum (f := fun i => (Fintype.card (A i p) : ℝ)) (fun i _ => Nat.cast_nonneg _) (mem_univ i)
    · refine Real.exp_le_exp.2 ((log_bound_liouville_flats (hρ i).1 hl₀ hlen).trans ?_)
      gcongr
      exact (hρ i).2
  have hallImpl : (Fintype.card (Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i)) : ℝ) ≤
      Real.exp (Fintype.card ι + (c * a + (Real.log #E + Γ / l₀ + 1))) := by
    rw [Fintype.card_sigma, Nat.cast_sum, Real.exp_add]
    refine (sum_le_card_nsmul _ _ _ fun i _ => htermImpl i).trans ?_
    rw [card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (exp_bound_real _) (Real.exp_pos _).le
  rcases (Fintype.card (Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i))).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 h0)).2 hallImpl

theorem polynomial_len (F : TensorValuation Λ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hE : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e)
    (hρ : ∀ i, 0 ≤ ρ i ∧ a * F.val (labelledTensor (ℓ i) id) + ρ i ≤ Γ) :
    F.val (labelledTensor (lenLenIntegral E len ℓ a ρ) id) ≤
      Γ + (L + F.g (id : Λ → Λ) * Real.log #E + F.g (id : Λ → Λ) * Real.log (Fintype.card ι)) := by
  have h0 : 0 ≤ F.g (id : Λ → Λ) * Real.log #E := mul_nonneg (F.value_nonneg_label_space_geometry _) (Real.log_natCast_nonneg _)
  refine (F.log_bound_comap_submodule _ id (s := Γ + L + F.g (id : Λ → Λ) * Real.log #E) (by positivity) fun i => ?_).trans_eq
    (by ring)
  have h1 := F.mul_le_max (tensorPower a (ℓ i)) (expLen E len (ρ i)) id
  rw [F.pow] at h1
  linarith [F.polynomial_exp_len (hρ i).1 hL hE, (hρ i).2]

theorem polynomial_bound_liouville_flats (f : TensorValuation Λ) (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    a * f.val (labelledTensor (ℓ i) id) + f.val (labelledTensor (expLen E len (ρ i)) id) ≤ f.val (labelledTensor (lenLenIntegral E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ _ (value_ne_zero_node_gt_add h a) (exp_len_ne_zero hE)]
  exact f.is_empty_or_nonempty_finrank_bound_le (W := fun i p => (Fin a → A i p) × ExpLenCarrier E len (ρ i))
    (fun i => tensorKroneckerProduct (tensorPower a (ℓ i)) (expLen E len (ρ i))) id i

theorem polynomial_bound_len_integral [Nonempty Λ] (F : TensorValuation Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hℓ : ∀ i, Integral (ℓ i)) {i₀ : ι} (h₀ : ℓ i₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℕ) (Γ : ℝ), (∀ i, a * F.val (labelledTensor (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, Real.log (Fintype.card (Y p)) ≤ c * (Γ + a + 1) ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (c * (Γ + a + 1))) ∧
        F.val (labelledTensor b id) ≤ Γ + c ∧ ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (labelledTensor (ℓ i) id) + (Γ - a * F.val (labelledTensor (ℓ i) id)) * s ≤ f.val (labelledTensor b id) := by
  obtain ⟨e₀, he₀, hminImpl⟩ := exists_min_image E len hE
  have hl₀ := hlen e₀ he₀
  have hL : 0 ≤ ∑ e ∈ E, len e := sum_nonneg fun e he => (hlen e he).le
  have hLogIdentityLenIntegral : 0 ≤ Real.log #E := Real.log_natCast_nonneg _
  set c₀ := ∑ e ∈ E, len e + F.g (id : Λ → Λ) * Real.log #E + F.g (id : Λ → Λ) * Real.log (Fintype.card ι)
  set c₁ := ∑ i, expLeY (ℓ i)
  set c₂ : ℝ := ∑ p, ∑ i, (Fintype.card (A i p) : ℝ)
  set c₃ : ℝ := Fintype.card Λ / len e₀
  set c₄ : ℝ := Fintype.card Λ * (Fintype.card ι + Real.log #E + 1)
  have hc₀ : 0 ≤ c₀ := by
    have := F.value_nonneg_label_space_geometry (id : Λ → Λ)
    have := Real.log_natCast_nonneg (Fintype.card ι)
    positivity
  have hc₁ : 0 ≤ c₁ := sum_nonneg fun _ _ => value_nonneg_approx _
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  have hc₄ : 0 ≤ c₄ := by positivity
  refine ⟨c₀ + c₁ + c₂ + c₃ + c₄, by positivity, fun a Γ hΓ => ?_⟩
  have hF0 : ∀ i, 0 ≤ a * F.val (labelledTensor (ℓ i) id) := fun i => mul_nonneg a.cast_nonneg (F.value_nonneg_labelled_tensor _)
  have hValueNonnegLenIntegral : 0 ≤ Γ := (hF0 i₀).trans (hΓ i₀)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨_, inferInstance, lenLenIntegral E len ℓ a fun i => Γ - a * F.val (labelledTensor (ℓ i) id), integral_len hℓ,
    len_ne_zero hE h₀, ?_, fun z => (len_le_exp z).trans (Real.exp_le_exp.2 ?_), ?_, fun f => ?_⟩
  · refine (sum_le_sum fun p _ => len_le_card hl₀ hminImpl hValueNonnegLenIntegral
      (fun i => ⟨sub_nonneg.2 (hΓ i), sub_le_self _ (hF0 i)⟩) p).trans ?_
    have : ∑ p : Λ, ((Fintype.card ι : ℝ) + ((∑ i, (Fintype.card (A i p) : ℝ)) * a +
        (Real.log #E + Γ / len e₀ + 1))) = c₂ * a + c₃ * Γ + c₄ := by
      simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, c₂, c₃, c₄]
      ring
    rw [this]
    have : 0 ≤ (c₀ + c₁) * (Γ + a + 1) + c₂ * (Γ + 1) + c₃ * (a + 1) + c₄ * (Γ + a) := by positivity
    linarith
  · have : 0 ≤ (c₀ + c₂ + c₃ + c₄) * (Γ + a + 1) + c₁ * (Γ + 1) := by positivity
    linarith
  · refine (polynomial_len F hL hValueNonnegLenIntegral (fun e he => ⟨hlen e he, ?_, hF e he⟩)
      fun i => ⟨sub_nonneg.2 (hΓ i), by linarith⟩).trans (by linarith)
    exact single_le_sum (fun e he => (hlen e he).le) he
  · obtain ⟨s, hs, hd, hg⟩ := f.gen_eq_algebra_map hlen
    refine ⟨s, hs, hd, fun i hi => (add_le_add le_rfl (hg _ (sub_nonneg.2 (hΓ i)))).trans ?_⟩
    exact polynomial_bound_liouville_flats (ρ := fun i => Γ - a * F.val (labelledTensor (ℓ i) id)) f hE hi

end Liouville

end ArithmeticProofFramework
