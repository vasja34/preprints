-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.OfNatCond

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section
namespace LtMulDivSuccLogMonoRightTheory

variable {V : Val} {frameInProof : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def integralIdentity (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def GenElimCondition (V : Val) (frameInProof : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ integralIdentity W k → D * integralIdentity W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ integralIdentity W k ≤ integralIdentity W' (k / μ) ∧ 2 * integralIdentity W' (k / μ) ≤ A * integralIdentity W k ∧
      ∀ p : AddBoxData, i + (p.ep_impl + E) ≤ i₁ → CardBoxCondition frameInProof T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        CardBoxCondition frameInProof T h i (p + bkImpl K E (D * integralIdentity W k)) W (2 ^ (2 * k)) (b * k)

lemma mul_le_card_cons_to_nat {γ L k k' : ℕ} (hValuePosSideIdle : 0 < γ) (hLNonneg : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le hValuePosSideIdle, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) hValuePosSideIdle
  have constantZeroImpl : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, constantZeroImpl, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def leMulOfPosLeft (C μ : ℕ) : ℕ := 2 * μ * ofNatCondFinInf C + 1

lemma add_bound_le_mul_of_pos_left {μ X k k' : ℕ} (valueNeZeroLeMulOfPosLeft : 0 < μ) (mvPolynomialInProof : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * ofNatCondFinInf C + 2) * μ ≤ X) : ofNatCondFinInf C * k + 1 ≤ leMulOfPosLeft C μ * k' ∧ leMulOfPosLeft C μ * k' + ofNatCondFinInf C * k + 1 ≤ X * k' ∧
      leMulOfPosLeft C μ * (k' + 1) ≤ 2 * (2 * ofNatCondFinInf C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (ofNatCondFinInf C) h2
  have a2 := Nat.mul_le_mul_left (ofNatCondFinInf C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have a4Impl : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ valueNeZeroLeMulOfPosLeft
  have ackBoundPostCarrier : leMulOfPosLeft C μ * (k' + 1) ≤ leMulOfPosLeft C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [leMulOfPosLeft] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma exists_log_card (H : ValFrameConditionRestrict x c c₂ C) (H' : SecNilIsNilpotentSecData x C C') (E : FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (ofRealIdentity : c ≤ x)
    (xC : x ≤ C) (hOneBoundOfNatCond : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (tendstoGtAtTop : 0 < r) (valueNeZeroLeMulOfPosLeft : 0 < μ)
    (hX : (4 * ofNatCondFinInf C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : logLeNatAbs (x ^ l * w₀ * (x ^ r * (ofNatCondFinInf C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (hOneStrictBoundLeMulOfPosLeft : n ≤ κ)
    (hCardBoundLeMulOfPosLeft : r * C + 1 ≤ κ) (leMulOfPosLeftParameterChoices : leMulOfPosLeft C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    GenElimCondition V frameInProof T h i₀ i₁ K (ofNatCondFinInf C) μ (3 * r) (32 * (2 * ofNatCondFinInf C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * leMulOfPosLeft C μ * x ^ r * ofNatCondFinInf C)) k₀ W₀ v₁ := by
  intro i W k hi hk hkT hW hvImpl hD
  have SubgroupEquivSubCondition : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans ofRealIdentity
  have hOneBoundIdentity : 1 ≤ Λ := (one_bound_sign_type_div_le_div_left _).trans hΛ
  have hLeAddLeftIdentityValFrameCondition : 60 ≤ ofNatCondFinInf C := Nat.le_add_left _ _
  have hLeDivIffMulLeIdentity : κ ≤ k / μ := (Nat.le_div_iff_mul_le valueNeZeroLeMulOfPosLeft).2 (by omega)
  have k1Impl := Nat.mul_div_le k μ
  have matrixIdentityLeMulOfPosLeft := Nat.lt_mul_div_succ k valueNeZeroLeMulOfPosLeft
  generalize k / μ = k' at *
  have mvPolynomialInProof : 0 < k' := by omega
  have k2Impl : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ mvPolynomialInProof]
  have k3 : k' ≤ k := (Nat.le_mul_of_pos_left _ valueNeZeroLeMulOfPosLeft).trans k1Impl
  obtain ⟨l1, l2_impl, exp_le_norm⟩ := add_bound_le_mul_of_pos_left valueNeZeroLeMulOfPosLeft mvPolynomialInProof k1Impl k2Impl hX
  obtain ⟨w, w1Impl, w2_impl, submoduleExpSym, submoduleBoxValuations, hValuationEqMax⟩ := mul_le_add_of_nat_cond (C := C) (r := r) E.2.2.2.1 (hOneStrictBoundLeMulOfPosLeft.trans hLeDivIffMulLeIdentity) (hCardBoundLeMulOfPosLeft.trans hLeDivIffMulLeIdentity)
  have hLNonneg : 0 < leMulOfPosLeft C μ := Nat.succ_pos _
  generalize leMulOfPosLeft C μ = L at *
  have hLeMulOfPosLeft : 0 < w₀ := by omega
  have hPowEqLeMulOfPosLeftLeMulOfPosLeft : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ leMulOfPosLeftParameterChoices hPowEqLeMulOfPosLeftLeMulOfPosLeft
  have hValuePosLeMulOfPosLeft : 0 < β := by omega
  obtain ⟨B, G, constantZeroImpl, EvalEvalCondition, g1, g2, continuousLinearMapInProof, subgroupIsomorphic, decayLog⟩ := mul_le_card_cons_to_nat (by positivity) hLNonneg
    (leMulOfPosLeftParameterChoices.trans (Nat.pow_le_pow_right two_pos hLeDivIffMulLeIdentity)) k3
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at subgroupIsomorphic decayLog
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * ofNatCondFinInf C * integralIdentity W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (integralIdentity W k), ← hR] at hD ⊢
  have mvPolynomialEval : w ≤ ofNatCondFinInf C * k := le_trans (by omega) (Nat.mul_le_mul_left _ k3)
  have b1_impl : L * k' + ofNatCondFinInf C * k + 1 ≤ b := l2_impl.trans (hb ▸ Nat.mul_le_mul_left _ submoduleBoxValuations)
  have b2_impl : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have b3_impl : b ≤ x ^ r * (ofNatCondFinInf C * T) := by rw [hb]; gcongr; exact mvPolynomialEval.trans (by gcongr)
  have b4_impl : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k hLeAddLeftIdentityValFrameCondition; omega
  have log_le_mul : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k hLeAddLeftIdentityValFrameCondition; omega
  have R1Impl : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (ofNatCondFinInf C * (k + 1))) := by
          rw [hb]; gcongr; exact mvPolynomialEval.trans (by gcongr; omega)
      _ = R := by rw [hR, integralIdentity]; ring
  have R2Impl : integralIdentity W k ≤ W * L * (2 * g) * w :=
    calc integralIdentity W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact log_le_mul.trans (Nat.mul_le_mul_left _ submoduleBoxValuations)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← continuousLinearMapInProof]; ring
  have SubmoduleEvalCondition : c ^ r * (W * L * G) * 2 ^ (2 * k') * (ofNatCondFinInf C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (ofNatCondFinInf C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, integralIdentity]; ring
  have hMulEqLeMulOfPosLeftLeMulOfPosLeft : R ≤ Λ * R := Nat.le_mul_of_pos_left _ hOneBoundIdentity
  have ValFrameConditionRestrict : W ≤ W * L := Nat.le_mul_of_pos_right _ hLNonneg
  have hMulEqLeMulOfPosRightLeMulOfPosLeft : W ≤ W * L * G := ValFrameConditionRestrict.trans (Nat.le_mul_of_pos_right _ EvalEvalCondition)
  refine ⟨c ^ r * (W * L * G), hMulEqLeMulOfPosRightLeMulOfPosLeft.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp submoduleValFrameCellsData => ?_⟩
  · calc integralIdentity W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [integralIdentity]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact log_le_mul.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [integralIdentity, e0]; ring
  · calc 2 * integralIdentity (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [integralIdentity, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * ofNatCondFinInf C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [integralIdentity]; ring
  have eD : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have e3Impl : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have e4 : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have liftExistsNatGe : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ hValuePosLeMulOfPosLeft
  have impLieMem : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have subDepLeMulOfPosLeft : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (e4 ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (hvImpl.trans R2Impl)
  have b0Impl : 0 < b := by omega
  have hMulEqMulLeMulLeft : logLeNatAbs (β * b) ≤ Λ := (pow_le_pow_left_succ_le_succ_le (Nat.mul_le_mul_left _ b3_impl)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have T2Impl : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have SpanBoundArithmeticActionCondition : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have BsImpl := frame_in_proof_frame_flat_condition H E c1 ofRealIdentity xC hOneBoundOfNatCond (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) w1Impl w2_impl submoduleExpSym hValuationEqMax hi
    (by omega) (e4 ▸ g2) (hW₁.trans (hW.trans hMulEqLeMulOfPosRightLeMulOfPosLeft)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact R1Impl)
    SubmoduleEvalCondition (by omega)
    (hb ▸ (pow_le_pow_left_succ_le_succ_le (Nat.le_mul_of_pos_left _ hValuePosLeMulOfPosLeft)).trans hMulEqMulLeMulLeft) submoduleValFrameCellsData
  have BtImpl := frame_in_proof_of_nat_cond H' E (i := i + (p.ep_impl + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ b0Impl)) (hW₂.trans (hW.trans ValFrameConditionRestrict))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ b2_impl))) (e2 ▸ R1Impl) (by omega) (e3Impl ▸ hMulEqMulLeMulLeft)
  rw [e3Impl] at BtImpl
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at BsImpl
  have endInProof := frame_in_proof_box_use (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) hValuePosLeMulOfPosLeft constantZeroImpl
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 b1_impl (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) BsImpl BtImpl (frame_flat E.1 hi (by simp only [add_identity_add_box_data, bkImpl]; omega))
  refine CardBoxCondition.mono endInProof ?_ (frame_flat E.1 hi (by simp only [add_identity_add_box_data, bkImpl]; omega)) le_rfl le_rfl le_rfl
  have ratFuncAlgebraicClosure : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [AddBoxData.Le, add_identity_add_box_data, add_identity_ins_in_proof, add_identity_omega, add_identity_parameter_choices, add_identity_box_use, bkImpl, eD, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end LtMulDivSuccLogMonoRightTheory
end
end ArithmeticProofFramework.DyadicCycleBound
