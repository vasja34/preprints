-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.EvalIffLeZMod
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.FlatEvaluationAsymptotics

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open FlatHyperfilterLeAtTopTheory

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε δ : ℝ}

private theorem eval_iff_eq_zero_elim_distinct_le_p (hF : F.IsPositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((cMFieldProperties F I x b ε Ξ j).evalIff δ).mvPolynomialIteFalseRify F = 0 := by
  rw [eval_iff_eq_mv_polynomial F hF hδ, rec_inl_identity, mv_polynomial_identity_eval_iff_bound, add_neg_cancel, mul_zero]

private theorem eval_iff_ne_zero {Ξ j : ℕ} [Nonempty (UniformDyadicSample I j)] {u : MvPolynomialMatrix (UniformDyadicSample I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (evalEqZero s ((cMFieldProperties F I x b ε Ξ j).evalIff δ) u).T ≠ 0 := by
  have h := rec_inl_ne_zero (cMFieldPropertiesFlatEvaluationAsymptotics I x ε Ξ j) (ackBound (valuationBoundAevalIff I x) b Ξ) (δ := 1) (h := ε) (value_ne_zero_tendsto_gt_adjoin_identity x) hu s
  rw [rec_inl_identity]
  exact h

private theorem eval_iff_bound_elim_distinct_le_p (hF : F.IsPositivelyHomogeneous) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (UniformDyadicSample I j)] (s a : ℝ) :
    (evalEqZero s ((cMFieldProperties F I x b ε Ξ j).evalIff δ) ((cMFieldPropertiesUltrafilterRec I j x).evalIff a)).zModMaskRightNeZeroOfMul F ≤
      (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) ((cMFieldPropertiesUltrafilterRec I j x).evalIff a)).zModMaskRightNeZeroOfMul F := by
  have h := z_mod_bound_eval_iff_bound F s (τ := (cMFieldProperties F I x b ε Ξ j).evalIff δ) (u := (cMFieldPropertiesUltrafilterRec I j x).evalIff a)
    (eval_iff_ne_zero (value_ne_zero_tendsto_gt_adjoin_identity x) s) (value_ne_zero_tendsto_gt_adjoin_identity x) (eval_iff_ne_zero value_ne_zero_planar_tensor_families 0)
  rwa [eval_iff_eq_zero_elim_distinct_le_p hF hδ, add_zero] at h

theorem eval_iff_eq_zero (hF : F.IsPositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((cMFieldProperties F I x b ε Ξ j).evalIff δ).mvPolynomialIteFalseRify F = 0 := eval_iff_eq_zero_elim_distinct_le_p hF hδ Ξ j

theorem ideal_membership_le_add (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (cMFieldProperties F I x b ε Ξ j).idealMembership ≤ 2 + ε := by
  filter_upwards [(tendsto_gt_eval_iff I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := UniformDyadicSample.nonempty_of_is_pushforward h2
  have h3 := ideal_membership_bound_eval_iff_le_z_mod (cMFieldPropertiesFlatEvaluationAsymptotics I x ε Ξ j) (ackBound (valuationBoundAevalIff I x) b Ξ) zero_le_one hε
  rw [rec_inl_identity]
  exact h3.trans (by linarith)

private theorem z_mod_le_eval_iff (hF : F.IsPositivelyHomogeneous) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (UniformDyadicSample I j)] :
    (evalEqZero 1 (cMFieldProperties F I x b ε Ξ j) (MvPolynomialMatrix.sub_polynomial_matrix_congruence _)).zModMaskRightNeZeroOfMul F ≤
      (evalEqZero 1 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (MvPolynomialMatrix.sub_polynomial_matrix_congruence _)).zModMaskRightNeZeroOfMul F := by
  have conv := eval_iff_bound_planar_tensor_families F (eval_iff_ne_zero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (value_ne_zero_planar_tensor_families (A := UniformDyadicSample I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := eval_iff_eq_z_mod F hF 1 hδ.1.le (cMFieldProperties F I x b ε Ξ j) (MvPolynomialMatrix.sub_polynomial_matrix_congruence _)
  have h0 : (evalEqZero 0 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (MvPolynomialMatrix.sub_polynomial_matrix_congruence _)).zModMaskRightNeZeroOfMul F = 0 := eval_iff_eq_zero_elim_distinct_le_p hF hδ.1.le Ξ j
  simp only [eval_iff_identity_eval_iff, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem elim_distinct_le_eval_iff (hF : F.IsPositivelyHomogeneous) (hx : TagCondition I x) (hσ : 0 < valuationBoundAevalIff I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - gaussianRealRealTaggedFunctionalRealization (valuationBoundAevalIff I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), p ≤ (evalEqZero 1 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (MvPolynomialMatrix.sub_polynomial_matrix_congruence _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (one_strict_bound_planar_tensor_families hσ b)
  have differentiableOnEqExp : Real.log p / (1 + ε) < Real.log (1 - gaussianRealRealTaggedFunctionalRealization (valuationBoundAevalIff I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, ht1Impl, ht2Impl⟩ := exists_between differentiableOnEqExp
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [elim_distinct_le_z_mod hF hx.1.1 hσ hvImpl hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 ht2Impl) hm] with Ξ powerSeriesCoeffTarget
  filter_upwards [powerSeriesCoeffTarget, valuation_bound_filter I] with j h1 h2
  rw [exp_identity_eval_iff_bound F (eval_iff_ne_zero value_ne_zero_planar_tensor_families 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (z_mod_le_eval_iff hF hδ)

private theorem elim_distinct_le_m (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hσ : 0 < valuationBoundAevalIff I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      (evalEqZero δ ((cMFieldProperties F I x b ε Ξ j).evalIff δ) ((cMFieldPropertiesUltrafilterRec I j x).evalIff y)).zModMaskRightNeZeroOfMul F ≤ m := by
  obtain ⟨C, hC⟩ := at_top_le_log (b := b) hF hx hσ hvImpl hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have differentiableOnEqExp := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have equationInProof := (((differentiableOnEqExp.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have hbig := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, equationInProof, hbig, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have hOneLeExp : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((tendsto_gt_eval_iff_tendsto_gt_adjoin_identity hF hx hvImpl hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have hvalImpl : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, valuation_bound_filter I, hlim.eventually_lt_const (u := m) (by simpa [hvalImpl] using h2)]
    with j h5 h6Impl h7
  have conv := eval_iff_bound_planar_tensor_families F (eval_iff_ne_zero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (value_ne_zero_tendsto_gt_adjoin_identity (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) hOneLeExp
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := eval_iff_eq_z_mod F hF 1 hδ.le (cMFieldProperties F I x b ε Ξ j) ((cMFieldPropertiesUltrafilterRec I j x).evalIff (ε * Ξ))
  rw [mul_one, eval_iff_identity] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (eval_iff_bound_elim_distinct_le_p (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 hOneLeExp.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) hOneLeExp.1
  linarith

theorem elim_distinct_le_p (hF : F.IsPositivelyHomogeneous) (hx : TagCondition I x) (hσ : 0 < valuationBoundAevalIff I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      (evalEqZero 1 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (cMFieldPropertiesUltrafilterRec I j (aevalIffEvalIff x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, hm2Impl⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * valuationBoundAevalIff I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, hMatrixIdentityElimDistinctLeP, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using hm2Impl)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have hSBoundElimDistinctLeP : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le hSBoundElimDistinctLeP
  have hfarImpl := tendsto_gt_eval_iff_tendsto_gt_adjoin_identity hF hx.1.1 hvImpl hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at hfarImpl
  have hlt : S * ((y / S) ^ 2 * valuationBoundAevalIff I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * valuationBoundAevalIff I x ^ 2 / 2) = y ^ 2 * valuationBoundAevalIff I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * valuationBoundAevalIff I x ^ 2 / 2) (by positivity) hδ.1 hSBoundElimDistinctLeP
    linarith
  filter_upwards [elim_distinct_le_m hF hx.1.1 hσ hvImpl hε hδ.1 hy0 hm1] with Ξ powerSeriesCoeffTarget
  filter_upwards [powerSeriesCoeffTarget, valuation_bound_filter I, hfarImpl.eventually_lt_const hlt] with j h1 h2 h3
  have conv := eval_iff_bound_planar_tensor_families F (eval_iff_ne_zero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (value_ne_zero_tendsto_gt_adjoin_identity (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have is_open_mem_target := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have signIdentity := mul_le_mul_of_nonneg_left ((eval_iff_bound_elim_distinct_le_p (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_in_proof_comap_submodule (MvPolynomialMatrix.ZXCondition.refl_impl _) (eqv_eval_iff hx.1.1 hy0).1) one_pos).trans ?_
  rw [exp_identity_eval_iff_bound F (eval_iff_ne_zero (by exact value_ne_zero_tendsto_gt_adjoin_identity x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end ArithmeticProofFramework.FlatRealization
