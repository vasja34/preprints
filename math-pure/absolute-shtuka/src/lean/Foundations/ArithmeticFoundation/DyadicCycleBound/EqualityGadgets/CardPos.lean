-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.LoadState
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.HKOpt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section

variable {hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop} {D IsSymmSubCondition X : Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X]

lemma card_identity_card_pos : card (FrameCondition D IsSymmSubCondition) = 2 * (card D * card D) + card IsSymmSubCondition := by simp

lemma card_identity_equality_gadgets : card (SubringMvPowerSeries D IsSymmSubCondition) + card (TwoFamGenSymData D IsSymmSubCondition) = 640 * card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) ∧
    card (TwoFamGenSymData D IsSymmSubCondition) ≤ card (SubringMvPowerSeries D IsSymmSubCondition) := by
  have kinds : card (IsLeftIsRight D IsSymmSubCondition) + (card (TwoFamGenSymData D IsSymmSubCondition) + card (TwoFamGenSymData D IsSymmSubCondition)) = card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) := by
    rw [← Fintype.card_of_bijective (elim_subtype (D := D) (IsSymmSubCondition := IsSymmSubCondition)), Fintype.card_sum, Fintype.card_sum]
  have sum : card (SubringMvPowerSeries D IsSymmSubCondition) = card (IsLeftIsRight D IsSymmSubCondition) * 640 + card (TwoFamGenSymData D IsSymmSubCondition) * 1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega

private lemma log_pos_pos_node {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4 * (d * d))
  have high := Nat.pow_log_le_self 2 (x := 4 * (d * d)) (by positivity)
  refine ⟨Nat.log 2 (4 * (d * d)) + 1, 2 ^ (Nat.log 2 (4 * (d * d)) + 1) - 2 * (d * d), ?_, ?_, ?_⟩ <;> omega

section Count
variable (h8Impl : card (FrameCondition D IsSymmSubCondition) ≤ 8 * (card D * card D)) (h2 : card (FrameCondition D IsSymmSubCondition) ≤ 2 * card IsSymmSubCondition)

include h8Impl in
lemma card_bound_equality_gadgets : 40960 * card (SubringMvPowerSeries D IsSymmSubCondition) ≤ (40960 * card D) ^ 5 := by
  have h := (Nat.le_add_right _ _).trans_eq (card_identity_equality_gadgets (D := D) (IsSymmSubCondition := IsSymmSubCondition)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960 * card (SubringMvPowerSeries D IsSymmSubCondition)
      ≤ 40960 * (640 * (card D * (8 * (card D * card D) * (8 * (card D * card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960 ^ 2 * card D ^ 5 := by ring
    _ ≤ 40960 ^ 5 * card D ^ 5 := by gcongr; norm_num
    _ = (40960 * card D) ^ 5 := (mul_pow ..).symm

include h8Impl h2 in
lemma card_bound_card : (card (SubringMvPowerSeries D IsSymmSubCondition) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) := by
  have part : card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) ≤ 16 * card (TwoFamGenSymData D IsSymmSubCondition) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D * (card (FrameCondition D IsSymmSubCondition) * card (FrameCondition D IsSymmSubCondition)) ≤ card D * (8 * (card D * card D) * (2 * card IsSymmSubCondition)) := by gcongr
      _ = 16 * card (TwoFamGenSymData D IsSymmSubCondition) := by simp only [Fintype.card_prod]; ring
  have hCastLeIdentityCardPos := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (card_identity_equality_gadgets (D := D) (IsSymmSubCondition := IsSymmSubCondition)).1
  push_cast at hCastLeIdentityCardPos sum
  linarith

end Count

private lemma mul_gt_card_pos {oneLeMulOfOneLeOfOneLe s : ℕ} {π : D → Equiv.Perm X} (h : SubmoduleFinrankBoundConditionDualNumberFilterCondition oneLeMulOfOneLeOfOneLe s π) :
    SubmoduleFinrankBoundConditionDualNumberFilterCondition oneLeMulOfOneLeOfOneLe s fun k : SubringMvPowerSeries D IsSymmSubCondition => sumLeIsNonarchimedean π k.1 true * (sumLeIsNonarchimedean π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hCommStateExistsCardComm, comm⟩ := h
  have hSubgroupEquivEqByCardPos : ∀ l : FrameCondition D IsSymmSubCondition, degreeEqValuation π l ∈ subgroupEquivUnfold e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have hSubgroupEquivEqByEqualityGadgets : ∀ (q : IsLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition) b, sumLeIsNonarchimedean π q b ∈ subgroupEquivUnfold e := by
    rintro (k | g) (_ | _)
    exacts [hSubgroupEquivEqByCardPos _, mul_mem (hSubgroupEquivEqByCardPos _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, hCommStateExistsCardComm, fun k => mul_mem (hSubgroupEquivEqByEqualityGadgets _ _) (inv_mem (hSubgroupEquivEqByEqualityGadgets _ _))⟩

private lemma mul_le_pow_card_pos {x x' d L c : ℕ} {δ Ψ toAffinePointGaussianRealDistConditionMono Φ toExtInProof : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ toExtInProof) (hΦ : x * d * Ψ ≤ Φ)
    (h : x' * L ^ 2 * toAffinePointGaussianRealDistConditionMono ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * toAffinePointGaussianRealDistConditionMono ≤ (1 + δ) * Φ + (d * c : ℕ) * toExtInProof ^ 2 :=
  calc x' * (d * (L * L) : ℕ) * toAffinePointGaussianRealDistConditionMono = d * (x' * L ^ 2 * toAffinePointGaussianRealDistConditionMono) := by push_cast; ring
    _ ≤ d * ((1 + δ) * x * Ψ + c * x' ^ 2) := by gcongr
    _ = (1 + δ) * (x * d * Ψ) + (d * c : ℕ) * x' ^ 2 := by push_cast;       ring
    _ ≤ (1 + δ) * Φ + (d * c : ℕ) * toExtInProof ^ 2 := by gcongr

private lemma pow_bound_in_proof_card_pos {u B : ℕ} {δ Φ toExtInProof : ℝ} (hValueNonneg : 0 ≤ δ) (hδ : δ ≤ 1) (hClosedBallMembership : 0 ≤ toExtInProof) (hX : toExtInProof ≤ B)
    (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * toExtInProof ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 :=
  calc (1 + δ) * Φ + u * toExtInProof ^ 2 ≤ (1 + δ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ ≤ (1 + 1 : ℝ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ = (u + 2 : ℝ) * B ^ 2 := by ring
    _ ≤ (u + 2 : ℝ) ^ 2 * B ^ 2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u + 2) * B : ℕ) ^ 2 := by push_cast; ring

private lemma add_le_pow_card_pos {x A m u c t : ℕ} {δ y Ψ Φ toExtInProof : ℝ} (hValueNonneg : 0 ≤ δ) (hδ : 4 * δ ≤ 1) (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ)
    (hx : x ≤ toExtInProof) (hy0 : 0 ≤ y) (hy : y ≤ toExtInProof) (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * toExtInProof ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * toExtInProof ^ 2 := by
  have hX : 0 ≤ toExtInProof := hy0.trans hy
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 ≤ 1 - 4 * δ := by linarith
  have once : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have valuationDistinctCardPos : (1 - 4 * δ) * (1 + δ) * (1 + δ) ≤ 1 - δ := by nlinarith [mul_nonneg hValueNonneg (mul_nonneg hValueNonneg hValueNonneg)]
  have main : x * m * ((1 + δ) * (Ψ / 640)) ≤ (1 - δ) * Φ + u * toExtInProof ^ 2 :=
    calc x * m * ((1 + δ) * (Ψ / 640)) ≤ x * ((1 - 4 * δ) * 640 * A) * ((1 + δ) * (Ψ / 640)) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (x * A * Ψ) := by ring
      _ ≤ (1 - 4 * δ) * (1 + δ) * ((1 + δ) * Φ + u * toExtInProof ^ 2) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (1 + δ) * Φ + (1 - 4 * δ) * (1 + δ) * (u * toExtInProof ^ 2) := by ring
      _ ≤ (1 - δ) * Φ + 1 * (u * toExtInProof ^ 2) := by gcongr
      _ = (1 - δ) * Φ + u * toExtInProof ^ 2 := by ring
  calc x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y)
      = x * m * ((1 + δ) * (Ψ / 640)) + m * c * (x * x + x * y) := by ring
    _ ≤ (1 - δ) * Φ + u * toExtInProof ^ 2 + m * c * (toExtInProof * toExtInProof + toExtInProof * toExtInProof) := by gcongr
    _ = (1 - δ) * Φ + (u + 2 * (m * c)) * toExtInProof ^ 2 := by ring
    _ ≤ (1 - δ) * Φ + t * toExtInProof ^ 2 := by gcongr

private lemma card_bound_card_pos {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma exists_card_merge (hh : ∀ 𝓕 p j, hyp 𝓕 p j → SubmoduleZModIdentity 𝓕 p j) {a : ℕ} (hL : card (FrameCondition D IsSymmSubCondition) = 2 ^ a)
    (hL2 : 2 ≤ card (FrameCondition D IsSymmSubCondition))
    (mvPolynomialIteFalseRify : (card (SubringMvPowerSeries D IsSymmSubCondition) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition)) (c : ℕ) :
    ∃ t f, OrderReductionHypothesesSubmodule hyp D (SubringMvPowerSeries D IsSymmSubCondition) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have hCardEqPowCardPos : card (BinaryVector a) = 2 ^ a := by simp
  obtain ⟨c₁, merge⟩ := cond_le_card D (BinaryVector a) (FrameCondition D IsSymmSubCondition) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq (hCardEqPowCardPos.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D IsSymmSubCondition c₁ hδ
  obtain ⟨t, h₁, hOffDiag, hd, hLamIdentityCardPos, hcountImpl⟩ : ∃ t, c₁ ≤ t ∧ c₁ * c₂ + c₂ ≤ t ∧ card D + 1 ≤ t ∧
      card D * c₁ + 2 * (card (SubringMvPowerSeries D IsSymmSubCondition) * c₂) ≤ t ∧ 6 + c₂ * (card D * c₁ + 3) ≤ t :=
    ⟨c₁ + (c₁ * c₂ + c₂) + (card D + 1) + (card D * c₁ + 2 * (card (SubringMvPowerSeries D IsSymmSubCondition) * c₂)) + (6 + c₂ * (card D * c₁ + 3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → BinaryVector a),
    fun 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy injRingHom sd hΦ H => ?_⟩
  have hX := H.value_nonneg_load_state
  obtain ⟨X, _, _, π, Ψ, hCommState, sym, state, contDiffAtIdentity⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.mul_lt_pow (by omega))
  obtain ⟨toAffinePointGaussianRealDistConditionMono, hMergeLift, hMergeLiftCardPos⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.add_strict_bound_load_state h₁) (contDiffAtIdentity.trans hΦ)
  have mulMemOfReal : (card X' : ℝ) * 2 ≤ toExtInProof :=
    le_trans (by exact_mod_cast card_bound_card_pos (hL2.trans_eq (hL.trans hCardEqPowCardPos.symm)) ε) hCommState
  have hCardIdentityCardPos : (card X' : ℝ) ≤ toExtInProof := by linarith
  have hXB : card X' ≤ B := by exact_mod_cast hCardIdentityCardPos.trans sd.nodes
  have hState := mul_le_pow_card_pos hδ.le hCardIdentityCardPos contDiffAtIdentity hMergeLiftCardPos
  rw [← Fintype.card_prod, ← Fintype.card_prod] at hState
  have load : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ hOffDiag)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D * c₁ + 2) * B) toAffinePointGaussianRealDistConditionMono ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) hMergeLift (load.trans_lt sd.load)
    (hState.trans (pow_bound_in_proof_card_pos hδ.le (by norm_num) hX sd.nodes hΦ)) sd.index_bound
    (sd.mul_bound_in_proof_count (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count : N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + t * B :=
    calc N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + 6 * B + c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
      _ = N + (6 + c₂ * (card D * c₁ + 3)) * B := by ring
      _ ≤ N + t * B := by gcongr
  obtain ⟨Y, _, e, hCommStateExistsCardComm, comm⟩ := mul_gt_card_pos (IsSymmSubCondition := IsSymmSubCondition) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, hCommStateExistsCardComm.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.valuation_lt_one_gaussian_real_dist_condition_mono (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have mvPowerSeriesConstantCoeffCardPos : 0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.value_nonneg_labelled_tensor) contDiffAtIdentity
  exact add_le_pow_card_pos hδ.le (by norm_num) hMergeLift.value_nonneg_labelled_tensor mvPowerSeriesConstantCoeffCardPos hCardIdentityCardPos (by positivity) (sd.inl_le_card (by omega)) mvPolynomialIteFalseRify hLamIdentityCardPos hState

lemma card_pos_submodule_z_mod_identity (hh : ∀ 𝓕 p j, hyp 𝓕 p j → SubmoduleZModIdentity 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ σ, 0 < card (SubringMvPowerSeries D (Fin σ)) ∧ 40960 * card (SubringMvPowerSeries D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, OrderReductionHypothesesSubmodule hyp D (SubringMvPowerSeries D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, ha, h8Impl, h2⟩ := log_pos_pos_node hD
  have hL : card (FrameCondition D (Fin σ)) = 2 ^ a := by rw [card_identity_card_pos, Fintype.card_fin, ha]
  have hdd := Nat.mul_pos hD hD
  have hσ : 0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ card_identity_equality_gadgets.2, card_bound_equality_gadgets (hL ▸ h8Impl), exists_card_merge hh hL (by omega)
    (card_bound_card (hL ▸ h8Impl) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
