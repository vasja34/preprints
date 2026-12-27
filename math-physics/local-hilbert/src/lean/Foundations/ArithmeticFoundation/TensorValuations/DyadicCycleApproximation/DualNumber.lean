-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.FramePre

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

open LevelReduction

theorem dual_number_dyadic_cycle_approximation (h₁ : PermConditionSubmoduleSpanCondition) (h₂ : SubmoduleSpanConditionDyadicCycleApproximation) : False := by
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := exists_log_card h₁ h₂
  obtain ⟨cp, hp⟩ := exists_log_injective_inr_gt
  obtain ⟨e', e8, par⟩ := exists_matrix_identity ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, ofRealIdentity, c3Impl, ofNatCond, xC, W⟩ := restrict_impl_restrict e'
  have htFinrankBound : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) e8).trans ofRealIdentity
  obtain ⟨C₁, polynomialMvPolynomial⟩ := maximal_ideal_identity c2 htFinrankBound ofNatCond xC c3Impl W
  obtain ⟨C₂, X⟩ := exists_c (c2.trans ((Nat.le_self_pow (by omega) c).trans htFinrankBound)) polynomialMvPolynomial
  obtain ⟨C₃, Y⟩ := total_degree_eq_zero (by omega) c2 ofRealIdentity ofNatCond xC c3Impl W polynomialMvPolynomial
  obtain ⟨n₁, β, K', K0, q⟩ := imp_intermediate_field h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.x2_impl h.pow_bound_in_proof_choice_lin_parameter_choices
  obtain ⟨ε⟩ := det_identity_lt_sum P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.ratFuncSubmodule h.l1 P.H.succ_pos h.add_le_pow_choice_succ_le_succ h.power_series_card_le h.l2_impl
    (le_trans (by omega) h.exp_le_norm) h.log_le_mul h.add_bound_choice_succ_le_succ
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.SubmoduleMatrixCondition × Bool ⊕ Fin P.matrixValFrameCellsData)
    (β := BinaryVector P.T) (by simpa [add_assoc] using h.exp_le_norm)
  have c0 : card Val.aevalEqZeroSValid.matrixSumProductFormulas = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@MatrixOverCondition Val.aevalEqZeroSValid) = 6561 := by rw [card_identity_sign_type_div_le_div_left, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, isDedekindDomainHeightOneSpectrum, v6, hCardEqCardFin⟩ := L Val.aevalEqZeroSValid P.D₁ 1 (P.l + 1) P.I₁ P.Co P.MatrixSubmoduleMvPolynomialCondition P.no (a * P.I₁ + 1) P.γ₁ P.mvPolynomialMatrixIdentity
    Val.val_in_proof_star_cast_gt_condition_mono h.one_mem_pow h.pow_bound_in_proof h.one_bound h.mul_bound_in_proof_choice_succ_le_succ h.pow_bound_in_proof_matrix_submodule_mv_polynomial_condition h.pow_divisibility_choice_succ_le_succ h.mul_le_pow_choice_succ_le_succ h.add_bound_matrix_submodule_mv_polynomial_condition h.one_bound_finrank_eq_submodule h.pow_bound_in_proof_choice_succ_le_succ_parameter_choices' le_rfl (cf ▸ h.add_lt_mv_polynomial)
  have countablePolynomial : card (P.matrixLst ⟨a, e, K, n₀, cp⟩ ε ψ cn).ValuationSubringInProof = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixValFrameCellsData) := by simp
  refine mid_cells (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.add_bound_choice_lin)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(unfold_finsupp_le h.d0_impl h.D1 _).trans (isDedekindDomainHeightOneSpectrum z).1, (isDedekindDomainHeightOneSpectrum z).2⟩) (fun f hf => ?_)
    fun j => frame_pre h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3) (v6 P.q₁ h.pow_bound_in_proof_choice_succ_le_succ (cf ▸ h.mv_polynomial_bound_choice_succ_le_succ) h.add_bound_choice_succ_le_succ_parameter_choices h.add_bound_frame_pre) ε ψ cn j
  exact frame_le_core_condition (𝓛 := P.matrixLst ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.frameInProof _, P.logConditionParameterChoices, 1, 1, P.c₁, P.σ₁⟩)
    (hCardEqCardFin P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.TwoNegCondition))) h.y1_impl
      (countablePolynomial ▸ h.matrix_bound_choice_succ_le_succ) rfl h.pow_bound_in_proof_choice_succ_le_succ_parameter_choices h.pow_bound_in_proof_exp_le_y h.D1 rfl (frame_flat_frame_pre h) h.pow_bound_in_proof_countable_polynomial h.small_in_proof_choice_succ_le_succ (countablePolynomial ▸ h.matrix_le_card_choice_succ_le_succ)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.b1_impl h.b2_impl (by positivity) h.b3_impl h.add_le_pow_choice_succ_le_succ h.power_series h.power_series_card_le
    h.b4_impl h.point_submodule_le_pow

end
end ArithmeticProofFramework.DyadicCycleBound
