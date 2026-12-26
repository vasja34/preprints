-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.LoadState

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section

variable {hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop}

private lemma add_le_pow_exists_card_comm {x d r c t : ℕ} {Ψ Φ toExtInProof : ℝ} (hr : 0 < r) (hx : x ≤ toExtInProof) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * toExtInProof ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have ht' : (d * r * c : ℝ) ≤ t := by exact_mod_cast ht
  calc x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) = 2 * (x * d * Ψ) + d * r * c * x ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 2 * Φ + t * toExtInProof ^ 2 := by gcongr

lemma add_gt_card_exists_card_comm (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ c', ∀ (𝒜 : SubmoduleFinAttributeCandData) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), GaussianRealDistCondition 𝒜 c nR N (valuation_lt_one_gaussian_real_dist_condition_mono π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → GaussianRealDistCondition 𝒜 c' nR (N + 6 * B) (valuation_lt_one_gaussian_real_dist_condition_mono fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, lab, V, hCardEqSqrt, ref, state, pow_le_pow_iff_right_one_lt_two, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (valuation_lt_one_gaussian_real_dist_condition_mono π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) lab V ref (injective_in_proof_grind_perm _)
    (fun k _ o => (pow_le_pow_iff_right_one_lt_two k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl hCardEqSqrt le_rfl le_rfl le_rfl
  · simpa using exp_le_y (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [Bd.valuationGrindPerm] using sq ω hω

lemma exists_card_comm (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, OrderReductionHypothesesSubmodule hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := add_gt_card_exists_card_comm D hr c
  obtain ⟨t, h1, h6Impl, hd⟩ : ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D * r * c' ≤ t :=
    ⟨c' + 6 + card D * r * c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hCommState, ⟨Y, _, e, hCommStateExistsCardComm, comm⟩, state, contDiffAtIdentity⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, hCommStateExistsCardComm.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.add_strict_bound_load_state h1) (contDiffAtIdentity.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have hCardIdentityExistsCardComm : card (Σ _ : D, Fin r) = card D * r := by simp
  rw [hCardIdentityExistsCardComm]
  exact add_le_pow_exists_card_comm hr hCommState contDiffAtIdentity hd

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
