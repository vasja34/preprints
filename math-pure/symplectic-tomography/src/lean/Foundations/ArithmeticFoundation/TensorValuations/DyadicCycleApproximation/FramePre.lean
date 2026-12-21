-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.ExistsMatrixIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

open LevelReduction

lemma det_identity_lt_sum (m l : ℕ) : Nonempty (BinaryVector m × BinaryVector l ≃+ BinaryVector (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := F) (BinaryVector m × BinaryVector l) (BinaryVector (m + l)) (by simp)).toAddEquiv⟩

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData}
lemma frame_flat_frame_pre (h : IdealIndRenameBindData k k4 P) : (P.frameInProof k).Flat 1 (1 + k.e * P.I₁) P.logConditionParameterChoices :=
  ⟨le_rfl, by simpa [PowBoundAddBoundLamSqLeData.frameInProof] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [PowBoundAddBoundLamSqLeData.frameInProof]; rw [if_neg (by omega), if_pos b']⟩
lemma frame_flat_dyadic_cycle_approximation (h : IdealIndRenameBindData k k4 P) : (P.frameInProof k).Flat (P.i₁ k) (P.frameFrame k) P.logConditionMatrixIdentity := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold PowBoundAddBoundLamSqLeData.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [PowBoundAddBoundLamSqLeData.frameInProof]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold PowBoundAddBoundLamSqLeData.i₁; omega
    simp only [PowBoundAddBoundLamSqLeData.frameInProof]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma frame_flat_frame_in_proof (r) : (P.frameInProof k).Flat (P.frameFrame k + 1) r P.h := by
  have : P.i₁ k ≤ P.frameFrame k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [PowBoundAddBoundLamSqLeData.frameInProof] <;> split_ifs <;> omega

lemma box_frame (h : IdealIndRenameBindData k k4 P) (X : ValFrameConditionBoxValuations k4.x k4.C k4.C₂) (Y : ValFrameCondition k4.e' k4.x k4.C k4.C₃) (hK : 0 < k4.K) {φ}
    (hφ : ValConditionEqualityGadgets (k4.x + 1) k4.K P.C₀ P.C₀' k4.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.TwoNegCondition * card (P.FactorialIndex k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixValFrameCellsData)))) (h2 : card J₂ ≤ P.W₀ + P.submoduleMatrixIdentity)
    (h3 : card Kv ≤ P.lamSubmodule k) (i) (hi : P.frameFrame k + 1 ≤ i) (hr : i + (P.powBoundCastInjective k k4).ep_impl ≤ P.r k k4) :
    @Box _ _ (P.vsImpl k k4 φ) (P.frameInProof k) P.h i (P.powBoundCastInjective k k4) _ (both
      (submoduleBoth (T := P.T) (J := J₁) (submoduleSubmonoidEnd := Fin P.T ⊕ Fin P.T) (Kv := BinaryVector (P.l + 1)))
      (both (submoduleBoth (J := J₂) (submoduleSubmonoidEnd := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (submoduleBoxEmpty (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.kkImpl))) (submoduleSubmonoidEnd := Fin (P.kkImpl - 2)) (Kv := Fin 2)))) := by
  let _ := P.vsImpl k k4 φ
  have env : FrameFlatCondition (P.vsImpl k k4 φ) (P.frameInProof k) k4.x k4.C P.T P.h (P.frameFrame k + 1) (P.r k k4) P.v₀ k4.K P.n :=
    ⟨frame_flat_frame_in_proof _, h.pow_bound_in_proof_choice_lin_parameter_choices', h.power_series, h.value_pos_choice_lin, h.pow_bound_add_bound_le, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.val_in_proof_sign_type_div_le_div_left a b).mono Val.inl_cast_add_emb, h.mul_le_pow_mono, h.pow_bound_in_proof_mono, h.pow_bound_in_proof_choice_lin_mono, h.add_bound_choice_lin⟩
  have e : (P.powBoundCastInjective k k4).ep_impl = 3 * P.subringInProof + 0 + (3 * P.subringInProof + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J submoduleSubmonoidEnd Kv : Type} (x : BinaryVector P.T → J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F), SignTypeExactsCondition (submoduleBoth x) :=
    fun x => SignTypeExactsCondition.adjoin_eq_top _
  have sc : ∀ x, SignTypeExactsCondition (submoduleBoxEmpty (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.kkImpl))) (submoduleSubmonoidEnd := Fin (P.kkImpl - 2))
    (Kv := Fin 2) x) := fun x => SignTypeExactsCondition.inl_mem_inr fun _ => SignTypeExactsCondition.inl_mem_inr fun _ => SignTypeExactsCondition.adjoin_eq_top _
  have b1_impl := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.subringInProof hi (by omega) rfl h.pow_bound_in_proof_omega h.card_bound_choice_lin h.pow_bound_in_proof_choice_lin_parameter_choices'' h.mul_bound_in_proof_parameter_choices h.mul_le_pow_choice_lin
    J₁ (Fin P.T ⊕ Fin P.T) (BinaryVector (P.l + 1)) h1 (by simp) (by simp)
  have b2_impl := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.subringInProof + 0)) _ (P.T + P.T) _ P.v P.subringInProof (by omega) (by omega) rfl h.pow_le_lam_submodule h.submodule_bound_choice_lin
    h.lam_submodule_bound h.mul_bound_in_proof_parameter_choices h.mul_le_pow_choice_lin J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have b3_impl := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.subringInProof + 0) + (3 * P.subringInProof + 0)) P.W₃ P.kkImpl P.kt P.z P.lam P.v (by omega)
    (by omega) h.log_lam_le_choice_lin h.pow_bound_in_proof_parameter_choices h.log_lam_le h.log_le_lam h.log_bound_choice_lin h.pow_bound_in_proof_kk_impl h.pow_bound_in_proof_choice_lin h.mul_bound_in_proof_choice_lin h.lam_le_pow (Fin P.W₃) (Fin (2 ^ (2 * P.kkImpl)))
    (Fin (P.kkImpl - 2)) (Fin 2) (by simp) (by simp) (by have := h.top_setoid_le; simp; omega)
  exact b1_impl.both (b2_impl.both b3_impl (sp (ι := Unit)) sc ((frame_flat_frame_in_proof (P.r k k4)).intermediate_field_gt (by omega) (by omega) (by
    change _ + (3 * P.subringInProof + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((frame_flat_frame_in_proof (P.r k k4)).intermediate_field_gt hi (by omega) hr)

lemma frame_pre (h : IdealIndRenameBindData k k4 P) (L : GenElimCondition k.a k.e k.K k.n₀) (X : ValFrameConditionBoxValuations k4.x k4.C k4.C₂) (Y : ValFrameCondition k4.e' k4.x k4.C k4.C₃)
    (hK : 0 < k4.K) {φ} (hφ : ValConditionEqualityGadgets (k4.x + 1) k4.K P.C₀ P.C₀' k4.β P.n φ) {V₁ : Val} {E : (P.LstLst k → F) → SubmoduleAddMonoidAlgebraFrame}
    (v1 : V₁.SubringLamCondition P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.matrixSumProductFormulas ≤ 2 * (k.e * P.I₁))
    (hE : @HasSubmoduleBound V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @MidSubmonoidEndCondition (P.vsImpl k k4 φ) (P.frameInProof k) (P.matrixLst k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.frameFrame k + 1) (P.r k k4) (P.p k k4) := by
  obtain ⟨ε₂⟩ := det_identity_lt_sum P.T₂ P.l₂
  have matrixIdentityEqToP : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.frameFrame k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold PowBoundAddBoundLamSqLeData.frameFrame; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, w1Impl, w2_impl, -, submoduleExpSym⟩ := L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.Ci P.logConditionMatrixSubmoduleMvPolynomialCondition P.subringMatrixIdentity
    (k.a * P.I₂ + 1) P.γ₂ P.hAddIdentity (v1.mono le_rfl le_rfl (by omega)) h.i1_impl (v2 ▸ h.i2_impl) h.i3_impl h.i4_impl h.pow_bound_in_proof_h_add_identity h.pow_divisibility h.mul_le_pow_parameter_choices h.add_bound_choice_cond_false h.one_bound_parameter_choices
    h.pow_bound_in_proof_gcongr le_rfl (lt_of_le_of_lt (by rw [card_identity_sign_type_div_le_div_left, v2]; gcongr) h.pow_strict_bound_choice_cond_false)
  have s1 := submoduleExpSym P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.LstLst k) ⟨P.frameInProof k, P.logConditionMatrixIdentity, P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.linearIndependentInProof h.one_bound_choice_cond_false h.card_bound_choice_cond_false (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.pow_bound_in_proof_linear_independent_in_proof) h.pow_bound_in_proof_choice_cond_false h.D1 rfl ((frame_flat_dyadic_cycle_approximation h).intermediate_field_gt (by omega) (by omega) (by omega))
    h.pow_bound_in_proof_linear_independent_cond h.small_in_proof h.card_le_pow_choice_cond_false h.pow_bound_in_proof_mono_submodule_loc_arg_data _ (@MonoSubmoduleLocArgData.loc V₁ (@matrix_in_proof_add_bound V₁) _ _ _ _ hE)
  clear submoduleExpSym
  revert E'
  rw [v2]
  intro E' w1Impl w2_impl s1
  let _ := P.vsImpl k k4 φ
  have ofRealIdentity : card (BinaryVector (P.T₂ + P.l₂) × P.LstLst k) = P.cardSubmodule k := by simp [PowBoundAddBoundLamSqLeData.cardSubmodule]
  have s2 := linear_independent_gt_sign_type (X := BinaryVector (P.T₂ + P.l₂) × P.LstLst k) (f := fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (ofRealIdentity ▸ h.linear_independent_le_pow) h.pow_strict_bound_parameter_choices h.pow_bound_in_proof_of_real_identity
  have s3Impl := submodule_frame_sum_product_formulas (T := P.T) (Q := Fin P.W₀) s2 w1Impl h.power_series (by simp) h.mul_le_submodule (by simpa using h.submodule_bound_choice_cond_false) h.pow_bound_in_proof_choice_cond_false_parameter_choices
    (by simpa [PowBoundAddBoundLamSqLeData.linearIndependentCond] using h.mul_le_pow_choice_cond_false)
  have subringBoxProdProdType : card (Fin P.W₀ × Fin (P.linearIndependentInProof false) ⊕ Fin P.submoduleMatrixIdentity × Fin (P.linearIndependentInProof true)) = P.submoduleMvPolynomial := by simp [PowBoundAddBoundLamSqLeData.submoduleMvPolynomial, PowBoundAddBoundLamSqLeData.linearIndependentInProof]
  have s4Impl := submodule_frame_sign_type (frameInProof := P.frameInProof k) (T := P.T) (W := P.W₃) (k := P.kkImpl)
    (J := Fin P.W₀ × Fin (P.linearIndependentInProof false) ⊕ Fin P.submoduleMatrixIdentity × Fin (P.linearIndependentInProof true))
    (c := P.c + (P.mvPolynomialPreLam k + (P.p₂ k).S) * 2 ^ P.T) w2_impl h.d0_impl h.d1 h.d2
    (fun i hi => (Val.val_in_proof_sign_type_div_le_div_left i.zero_le (by omega)).mono Val.inr_nat_add_emb)
    (le_trans (by gcongr; omega) h.d3) (subringBoxProdProdType ▸ h.mul_le_pow) ((frame_flat_dyadic_cycle_approximation h).intermediate_field_gt (by omega) (by omega) (by omega)) (subringBoxProdProdType ▸ h.valuation_identity_choice_cond_false)
  rw [ofRealIdentity, Fintype.card_fin] at s3Impl
  rw [subringBoxProdProdType] at s4Impl
  have cardGt : SubmoduleOwnBoth (P.frameInProof k) (P.i₁ k + j * P.k₁ k) (P.c + P.mvPolynomialPreLam k * 2 ^ P.T) (P.p₂ k + P.p₃) (submodulePrImpl (J := P.TwoNegCondition) E) _ :=
    ((SubmoduleOwnBoth.subring_linear_map (submodule_in_proof_own_both E)).trans ((((s3Impl.mono (q := P.p₂ k) h.mv_polynomial_bound_choice_cond_false rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((s4Impl.both fun _ => SignTypeExactsCondition.adjoin_eq_top _).mono (q := P.p₃) (by simp [PowBoundAddBoundLamSqLeData.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have synthInstanceCheckSynthOrder : SubmoduleOwnBoth (P.frameInProof k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k) ((P.matrixLst k ε ψ cn).oneLeValuation (submodulePrImpl E)) _ :=
    (SubmoduleOwnBoth.subring_linear_map (card_submodule_own_both (P.matrixLst k ε ψ cn) _)).trans (cardGt.both fun _ => SignTypeExactsCondition.adjoin_eq_top _)
  have e3Impl : (P.pre k).ep_impl = P.k₁ k := Nat.zero_add _
  have := frame_in_proof_own_both (h := P.h) (i₂ := P.frameFrame k + 1) (r := P.r k k4) synthInstanceCheckSynthOrder (fun x => (SignTypeExactsCondition.adjoin_eq_top _).mul ((SignTypeExactsCondition.adjoin_eq_top _).mul
    (SignTypeExactsCondition.inl_mem_inr fun _ => SignTypeExactsCondition.inl_mem_inr fun _ => SignTypeExactsCondition.adjoin_eq_top _))) (by omega) fun i a b =>
    box_frame h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, ofRealIdentity]; rfl) i a b
  rwa [e3Impl] at this

end
end ArithmeticProofFramework.DyadicCycleBound
