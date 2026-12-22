-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.EvalIffLeZMod
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.TendstoGtAdjoinIdentity
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.OneStrictBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

section dataAt
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : MvPolynomialMatrix A} (n : ℕ) {h : ℝ}

theorem z_mod_le_rec_inl (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (adjoinIdentityProductSubmodules (1 + h) c n).zModMaskRightNeZeroOfMul F - (1 + h + 7 * c.idealMembership) * Real.log (n + 1) -
      n * (evalEqZero (1 + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) c).zModMaskRightNeZeroOfMul F ≤
    (evalEqZero 1 ((recInlUltrafilterRec c n 1 h).up (-(recInlUltrafilterRec c n 1 h).mvPolynomialIteFalseRify F)) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).zModMaskRightNeZeroOfMul F := by
  have h2 := mv_polynomial_le_log F c n zero_le_one hh hc
  have h3 := adjoin_identity_le_z_mod F c n zero_le_one hh hc le_rfl
  rw [z_mod_identity_eval_iff_bound, adjoinIdentityProductSubmodules]
  linarith

theorem rec_inl_le_z_mod (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (evalEqZero 1 ((recInlUltrafilterRec c n 1 h).up (-(recInlUltrafilterRec c n 1 h).mvPolynomialIteFalseRify F)) (c.evalIff (h / (1 + h)))).zModMaskRightNeZeroOfMul F ≤
      (n + h / (1 + h)) * (evalEqZero (1 + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) c).zModMaskRightNeZeroOfMul F +
      (evalEqZero (1 + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (c.evalIff 0)).zModMaskRightNeZeroOfMul F / (1 + h) - (adjoinIdentityProductSubmodules (1 + h) c n).zModMaskRightNeZeroOfMul F +
      (1 + 7 * (1 + h / (1 + h)) * c.idealMembership) * Real.log (n + 1) := by
  have h1 := z_mod_bound_eval_iff_bound F 1 (rec_inl_ne_zero c n hc value_ne_zero_planar_tensor_families 1 (δ := 1) (h := h)) value_ne_zero_planar_tensor_families
    (rec_inl_ne_zero c n hc value_ne_zero_planar_tensor_families 0)
  have h3 := adjoin_identity_le_z_mod F c n zero_le_one hh hc le_rfl
  have h4 := eval_iff_le_z_mod F c n one_pos hh hc le_rfl
  rw [z_mod_eq_zero_eval_iff_bound F zero_le_one] at h1
  rw [z_mod_identity_eval_iff_bound, adjoinIdentityProductSubmodules]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (evalEqZero (1 + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) c).zModMaskRightNeZeroOfMul F
  set P₀ := (evalEqZero (1 + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (c.evalIff 0)).zModMaskRightNeZeroOfMul F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.idealMembership * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.idealMembership * ν := by
    field_simp
    ring
  linarith
end dataAt

def eventuallyConstLt (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def ackBound (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (eventuallyConstLt σ b Ξ) / Ξ⌋₊

theorem tendsto_at_top_flat_evaluation_asymptotics {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (eventuallyConstLt σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [eventuallyConstLt]
  ring

theorem tendsto_gt_ack_bound_flat_evaluation_asymptotics {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((ackBound σ b Ξ : ℝ) + 1) / Real.exp (eventuallyConstLt σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (tendsto_at_top_flat_evaluation_asymptotics hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (ackBound σ b Ξ : ℝ) ≤ Real.exp (eventuallyConstLt σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem log_bound_flat_evaluation_asymptotics (σ b : ℝ) {Ξ : ℕ} (powerSeriesCoeffTarget : 0 < Ξ) : eventuallyConstLt σ b Ξ - Real.log Ξ ≤ Real.log (ackBound σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (eventuallyConstLt σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε : ℝ}

abbrev cMFieldPropertiesFlatEvaluationAsymptotics (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (ε : ℝ) (Ξ j : ℕ) : MvPolynomialMatrix (UniformDyadicSample I j) :=
  (cMFieldPropertiesUltrafilterRec I j x).evalIff ((1 + ε) * Ξ)

theorem rec_inl_identity (Ξ j : ℕ) : cMFieldProperties F I x b ε Ξ j = (recInlUltrafilterRec (cMFieldPropertiesFlatEvaluationAsymptotics I x ε Ξ j) (ackBound (valuationBoundAevalIff I x) b Ξ) 1 ε).up
    (-(recInlUltrafilterRec (cMFieldPropertiesFlatEvaluationAsymptotics I x ε Ξ j) (ackBound (valuationBoundAevalIff I x) b Ξ) 1 ε).mvPolynomialIteFalseRify F) := by
  rw [cMFieldPropertiesFlatEvaluationAsymptotics, mul_comm]
  rfl

theorem tendsto_gt_ideal_membership (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j => (cMFieldPropertiesFlatEvaluationAsymptotics I x ε Ξ j).idealMembership) elimDistinct (𝓝 0) :=
  (tendsto_gt_eval_iff I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hσ : 0 < valuationBoundAevalIff I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (hε : 0 < ε)
include hF hx hσ hvImpl hε

theorem elim_distinct_le_ack_bound {ϑ : ℝ} (h0 : 0 < ϑ) (hValuePosLimConstAddLe : ϑ < 1 - gaussianRealRealTaggedFunctionalRealization (valuationBoundAevalIff I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      (1 + ε) * (Real.log (ackBound (valuationBoundAevalIff I x) b Ξ + 1) + ackBound (valuationBoundAevalIff I x) b Ξ * (Ξ ^ 2 * valuationBoundAevalIff I x ^ 2 / 2) + Real.log ϑ) ≤
        (adjoinIdentityProductSubmodules (1 + ε) (cMFieldPropertiesFlatEvaluationAsymptotics I x ε Ξ j) (ackBound (valuationBoundAevalIff I x) b Ξ)).zModMaskRightNeZeroOfMul F := by
  have hl : 0 < 1 + ε := by positivity
  have hdivImpl := tendsto_gt_ack_bound_flat_evaluation_asymptotics hσ b
  have hlim := (tendsto_gt_exp_max (valuationBoundAevalIff I x) b).sub hdivImpl
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt hValuePosLimConstAddLe, hdivImpl.eventually_le_const one_pos] with Ξ h1 h2
  have hT := tendsto_gt_adjoin_identity hF hx hvImpl hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, hexpImpl⟩ := tendsto_le_exp F elimDistinct (valuation_bound_filter I) hl (tendsto_gt_ideal_membership hε.le Ξ)
    (tendsto_gt_eval_iff_planar_tensor_families hF hx hvImpl hl Ξ.cast_nonneg) hT (ackBound (valuationBoundAevalIff I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * valuationBoundAevalIff I x ^ 2 / 2) = Real.exp (eventuallyConstLt (valuationBoundAevalIff I x) b Ξ) := by
    rw [← Real.exp_add, eventuallyConstLt, neg_add_eq_sub]
  have hlowImpl := pow_le_n (ge_of_tendsto' hT fun _ => KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) hexpImpl
  rw [hQ] at hlowImpl
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le hlowImpl
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have hNeInProof : (adjoinIdentityProductSubmodules (1 + ε) (cMFieldPropertiesFlatEvaluationAsymptotics I x ε Ξ j) (ackBound (valuationBoundAevalIff I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [KroneckerMapTraceEnd.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [exp_identity_eval_iff_bound F hNeInProof] at hj
  have differentiableOnEqExp := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at differentiableOnEqExp

theorem elim_distinct_le_z_mod {ϑ m : ℝ} (h0 : 0 < ϑ) (hValuePosLimConstAddLe : ϑ < 1 - gaussianRealRealTaggedFunctionalRealization (valuationBoundAevalIff I x) b) (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), m ≤ (evalEqZero 1 (cMFieldProperties F I x b ε Ξ j) (MvPolynomialMatrix.sub_polynomial_matrix_congruence _)).zModMaskRightNeZeroOfMul F := by
  filter_upwards [elim_distinct_le_ack_bound hF hx hσ hvImpl hε h0 hValuePosLimConstAddLe] with Ξ powerSeriesCoeffTarget
  set n := ackBound (valuationBoundAevalIff I x) b Ξ
  have hP := tendsto_gt_eval_iff_tendsto_gt_adjoin_identity hF hx hvImpl (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * valuationBoundAevalIff I x ^ 2 / 2
  have hlim := (((((tendsto_gt_ideal_membership (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [powerSeriesCoeffTarget, valuation_bound_filter I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := z_mod_le_rec_inl F n hε.le (c := cMFieldPropertiesFlatEvaluationAsymptotics I x ε Ξ j) (value_ne_zero_tendsto_gt_adjoin_identity x)
  rw [rec_inl_identity]
  linarith

theorem at_top_le_log : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
    (evalEqZero 1 (cMFieldProperties F I x b ε Ξ j) ((cMFieldPropertiesUltrafilterRec I j x).evalIff (ε * Ξ))).zModMaskRightNeZeroOfMul F ≤ ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, hValuePosLimConstAddLe⟩ := exists_between (sub_pos.2 (one_strict_bound_planar_tensor_families hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [elim_distinct_le_ack_bound hF hx hσ hvImpl hε h0 hValuePosLimConstAddLe, eventually_gt_atTop 0] with Ξ powerSeriesCoeffTarget hpos
  have hν := mul_le_mul_of_nonneg_left (log_bound_flat_evaluation_asymptotics (valuationBoundAevalIff I x) b hpos) hε.le
  rw [eventuallyConstLt] at hν
  set n := ackBound (valuationBoundAevalIff I x) b Ξ
  have hP := tendsto_gt_eval_iff_tendsto_gt_adjoin_identity hF hx hvImpl hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * valuationBoundAevalIff I x ^ 2 / 2
  have hP₀ := tendsto_gt_eval_iff_tendsto_gt_adjoin_identity hF hx hvImpl hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((tendsto_gt_ideal_membership (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [powerSeriesCoeffTarget, valuation_bound_filter I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := rec_inl_le_z_mod F n hε.le (c := cMFieldPropertiesFlatEvaluationAsymptotics I x ε Ξ j) (value_ne_zero_tendsto_gt_adjoin_identity x)
  have hbEq : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [eval_iff_identity, eval_iff_identity, hbEq, zero_mul] at h4
  rw [mul_zero] at h3
  rw [rec_inl_identity]
  linarith

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
