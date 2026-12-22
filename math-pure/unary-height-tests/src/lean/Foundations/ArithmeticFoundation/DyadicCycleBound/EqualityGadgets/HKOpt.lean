-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.GaussianRealDistConditionMono
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.BitOpt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

abbrev SubringMvPowerSeries (D IsSymmSubCondition : Type) :=
  Σ q : IsLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition, Fin (q.elim (fun _ => 640) fun _ => 1279)

open ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof in
theorem star (D IsSymmSubCondition : Type) [Fintype D] [Fintype IsSymmSubCondition] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : SubmoduleFinAttributeCandData) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ), 𝒜.SubringLamCondition → 𝒜.k < 𝒜.km →
    SubmoduleZModIdentity 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    GaussianRealDistCondition 𝒜 c nR N (fun (k : D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) b o => (valuation_lt_one_gaussian_real_dist_condition_mono π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.logHeightLeFinrankPreLam c' ≤ 𝒜.nb →
    GaussianRealDistCondition (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X)) (fun (k : SubringMvPowerSeries D IsSymmSubCondition) b => sumLeIsNonarchimedean π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * ((1 + ε) * (1 + ε⁻¹)))
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (TwoFamGenSymData D IsSymmSubCondition) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (IsLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition) (Fin 5) finInf (by rintro (_ | _) <;> simp)
    (card (IsLeftIsRight D IsSymmSubCondition) * (c₁ + 2) + card (FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) + card (TwoFamGenSymData D IsSymmSubCondition × Fin 4) + 22 * c₁ + 7000) hε
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + (t + 4) * card (TwoFamGenSymData D IsSymmSubCondition) + t + card (FrameCondition D IsSymmSubCondition) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, lab, V, hR, hExpIdentityHKOpt, hst, hobImpl, hK, hΨ⟩ hz hB hnb heightLeFinrank => ?_⟩
  have hG : 4 * card (TwoFamGenSymData D IsSymmSubCondition) ≤ (t + 4) * card (TwoFamGenSymData D IsSymmSubCondition) := Nat.mul_le_mul_right _ (by omega)
  have hValuationIdentityHKOpt : c₂ * (2 * K + 1) + 40 * (K + 1) ≤ c' * (K + 1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K + 1) (by omega : 2 * c₂ + 40 ≤ c'))
  obtain ⟨V', hHKHKOpt, s₁⟩ := power_series_expand ok hk hψ hExpIdentityHKOpt (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (pow_bound_le (by omega))) heightLeFinrank)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (SubringIsomorphic.fin.mono (by omega)) pow_bound_in_proof_is_saturated)) heightLeFinrank) hst
  obtain ⟨n', hn'⟩ : ∃ n' : IntermediateFieldFinInf D IsSymmSubCondition → X → (R ⊕ ((TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have hMonoConditionEqHn : ∀ k o, MonoCondition 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (hobImpl k o).comp _
  have hK' : ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have hMulLeLam : ∀ ω, ValuationCondition 𝒜.σ₁ (lab' lab (𝒜.P.i₀ + 𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω : ℝ) ^ 2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (valuation_condition_gt_inl hω)
  have hμ := fun o => hc₁ ▸ mono_condition_card (fun u b => Sum.inr (u, b)) o hMonoConditionEqHn
  have mvPolynomialIffEval : ∀ ω o g row, (evalGtIdentity n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8 * toAffinePoint (evalGtIdentity n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    row_le_mul (c := toAffinePoint (injectiveInjective (n' · · ω) o g)) (by have := injective_injective_bound (n := (n' · · ω)) o g; have := hK' (toAffinePointSumLeIsNonarchimedean g) o ω; omega)
  have s₂ := DualNumberInProof.mv_polynomial_gt_bit (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => exp_le_y (hMulLeLam ω hω) hB) s₁
  have s₃ := mv_polynomial_card (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => sumLeIsNonarchimedean π q b) _ (2 * K) _ (3 * B) _ _ V' hHKHKOpt
    (fun q b => (sumLeIsNonarchimedean π q b).injective)
    (fun q p o => (mono_condition_gt (fun k o => (hMonoConditionEqHn k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => exp_bound_fin_inf (fun _ _ => rfl) (mvPolynomialIffEval ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (bounded_degree_membership_fin_inf (fun _ _ => rfl) (mvPolynomialIffEval ω)).trans (Nat.mul_le_mul_left 3 (exp_le_y (hMulLeLam ω hω) hB)))
    fun ω hω => bit_le_card (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (inr_bound_bit_opt hω)
      (hMulLeLam ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have : card (TwoFamGenSymData D IsSymmSubCondition) * 3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod,        Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card           X * 𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega : 31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega : 4 * card (TwoFamGenSymData D IsSymmSubCondition) ≤ c')]
  · have pos : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
    have h1 : ((1 + δ) * card (TwoFamGenSymData D IsSymmSubCondition) + c₂ : ℝ) ≤ c' := by
      have : t * card (TwoFamGenSymData D IsSymmSubCondition) + c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2 : (2 * ((1 + ε) * (1 + ε⁻¹)) : ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega : t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
