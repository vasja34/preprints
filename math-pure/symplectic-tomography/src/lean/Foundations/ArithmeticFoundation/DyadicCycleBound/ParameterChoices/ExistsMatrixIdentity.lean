-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.PreLam
import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.MatrixIdentity
import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.ChoiceCondFalse
import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.ChoiceLin
import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.TacticLocalMacro

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound

private theorem Choice.eval_iff_aeval {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g) : IdealIndRenameBindData k k4 P :=
  ⟨h.one_mem_pow, h.pow_bound_in_proof, h.one_bound, h.mul_bound_in_proof_choice_succ_le_succ, h.pow_bound_in_proof_matrix_submodule_mv_polynomial_condition, h.pow_divisibility_choice_succ_le_succ, h.mul_le_pow_choice_succ_le_succ, h.add_bound_matrix_submodule_mv_polynomial_condition, h.one_bound_finrank_eq_submodule, h.pow_bound_in_proof_choice_succ_le_succ_parameter_choices', h.add_lt_mv_polynomial, h.pow_bound_in_proof_choice_succ_le_succ, h.mv_polynomial_bound_choice_succ_le_succ, h.add_bound_choice_succ_le_succ_parameter_choices, h.add_bound_frame_pre, h.matrix_bound_choice_succ_le_succ, h.pow_bound_in_proof_choice_succ_le_succ_parameter_choices,
    h.pow_bound_in_proof_exp_le_y, h.pow_bound_in_proof_countable_polynomial, h.small_in_proof_choice_succ_le_succ, h.matrix_le_card_choice_succ_le_succ, h.y1_impl, h.d0_impl, h.one_bound_choice_succ_le_succ, h.submodule_le, h.submodule_in_proof_choice_succ_le_succ, h.exp_le_y, h.l2_impl, h.exp_le_norm, h.log_le_mul, h.add_bound_choice_succ_le_succ, h.add_le_pow_choice_succ_le_succ, h.power_series_card_le, h.power_series, h.b1_impl,
    h.b2_impl, h.b3_impl, h.b4_impl, h.point_submodule_le_pow, h.i1_impl, h.i2_impl, h.i3_impl, h.i4_impl, h.pow_bound_in_proof_h_add_identity, h.pow_divisibility, h.mul_le_pow_parameter_choices, h.add_bound_choice_cond_false, h.one_bound_parameter_choices, h.pow_bound_in_proof_gcongr, h.pow_strict_bound_choice_cond_false, h.one_bound_choice_cond_false, h.card_bound_choice_cond_false, h.pow_bound_in_proof_linear_independent_in_proof,
    h.pow_bound_in_proof_choice_cond_false, h.pow_bound_in_proof_linear_independent_cond, h.small_in_proof, h.card_le_pow_choice_cond_false, h.pow_bound_in_proof_mono_submodule_loc_arg_data, h.linear_independent_le_pow, h.pow_strict_bound_parameter_choices, h.pow_bound_in_proof_of_real_identity, h.mul_le_submodule, h.submodule_bound_choice_cond_false, h.pow_bound_in_proof_choice_cond_false_parameter_choices, h.mul_le_pow_choice_cond_false, h.mv_polynomial_bound_choice_cond_false, h.inr_le_card, h.has_deriv_at_gt_eval, h.mul_identity_card_gt_le, h.mul_le_pow,
    h.valuation_identity_choice_cond_false, h.one_bound_choice_lin, h.x2_impl, h.pow_bound_in_proof_choice_lin_parameter_choices, h.pow_bound_in_proof_choice_lin_parameter_choices', h.value_pos_choice_lin, h.pow_bound_add_bound_le, h.mul_le_pow_mono, h.pow_bound_in_proof_mono, h.pow_bound_in_proof_choice_lin_mono, h.add_bound_choice_lin, h.pow_bound_in_proof_omega, h.card_bound_choice_lin, h.pow_bound_in_proof_choice_lin_parameter_choices'', h.mul_bound_in_proof_parameter_choices, h.mul_le_pow_choice_lin, h.pow_le_lam_submodule,
    h.submodule_bound_choice_lin, h.lam_submodule_bound, h.log_lam_le_choice_lin, h.pow_bound_in_proof_parameter_choices, h.log_lam_le, h.log_le_lam, h.log_bound_choice_lin, h.pow_bound_in_proof_kk_impl, h.pow_bound_in_proof_choice_lin, h.mul_bound_in_proof_choice_lin, h.lam_le_pow, h.top_setoid_le, h.matrix_lst_frame⟩


theorem exists_matrix_identity (k : FrameElimCondition) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ k4 : PreData, k4.e' = e' →
    0 < k4.K → ∃ P, IdealIndRenameBindData k k4 P := by
  obtain ⟨e', e8, H⟩ := matrix_identity_parameter_choices k h1 h3
  refine ⟨e', e8, fun k4 he _ => ?_⟩
  obtain ⟨P, g, h⟩ := H k4 he
  exact ⟨P, h.eval_iff_aeval⟩

end ArithmeticProofFramework.DyadicCycleBound
