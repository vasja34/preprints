-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.MeasureEqProd
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.YIdentity
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralLeReal

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.SkelGaussSumVertexParData
open RadialMetricAction
universe u

theorem measure_eq_gaussian_real (p q r : ℝ) : (measureTaggedFunctionalRealization p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [measureTaggedFunctionalRealization, Measure.map_map measurable_fst (by fun_prop), ← fst, Measure.map_map (by fun_prop) measurable_fst,
    fst]
  rfl

theorem max_identity_box_valuation_bound_eq {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} (hm : M.mass = 1) (y : M.F) {y' : M.F}
    (h0 : y'.firstMoment = 0) (ϑ : ℝ) :
    jd (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ L2Filtration.jointRankMeasure y y' := by
  have snd := L2Filtration.integrable_gt_measure_matrix_identity y y'
  have univSupSubEqApp : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (L2Filtration.jointRankMeasure y y') := snd.add (integrable_const ϑ)
  have integralIdentityCoeffIdentity : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (L2Filtration.jointRankMeasure y y') :=
    IntegrableConstIsFiniteMeasureTheory.integrable_gt_volume ((L2Filtration.integrable_gt_prod_identity y y').sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [max_identity_integral_congr_ae_of_forall_eq hm, split]
  rw [integral_add univSupSubEqApp integralIdentityCoeffIdentity, integral_add snd (integrable_const ϑ), ← L2Filtration.measure_identity_model, h0, integral_const,
    L2Filtration.measure_identity_mem_lp_gt_measure, FiniteMassSubmoduleSystem.matrix_eq_range, hm, one_smul, zero_add]

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {Q : PartitionPath N → Prop}
  {F : PartitionPath N → M.F} (h : HasGaussianChainLaw Q F) {I : Finset N} {x x' : PartitionPath N}
include h

theorem measure_identity_box_valuation_bound_eq (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    ∃ q r, L2Filtration.jointRankMeasure (F x) (F x') = measureTaggedFunctionalRealization x.norm q r ∧ PartitionPath.entropyProfileDist I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have cs := PartitionPath.entropy_pairing_sq_le hc.1 hc.2.1
  rw [← hc.1.norm_eq_valuation_bound, ← hc.2.1.norm_eq_valuation_bound] at cs
  obtain ⟨-, h₂, h₃⟩ := CongrDistLimUnderTheory.covariance_sqrt_factorization (sq_nonneg _) (sq_nonneg _) cs
  rw [Real.sqrt_sq x.norm_nonneg_partition_path_norm] at h₂ h₃
  refine ⟨_, _, L2Filtration.measure_identity _ _ fun a b => (real_identity_measure_eq_prod _ _ _ a b).trans
    (h I x x' hx hx' hc _ _ _ hc.1.norm_eq_valuation_bound h₂ (h₃.trans hc.2.1.norm_eq_valuation_bound) a b).symm, ?_⟩
  rw [PartitionPath.valuation_bound_identity_partition_path hc.1 hc.2.1, ← hc.1.norm_eq_valuation_bound, ← hc.2.1.norm_eq_valuation_bound]
  linear_combination 2 * h₂ - h₃

theorem dist_identity_filtration_step_cardinality (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    dist (F x) (F x') = PartitionPath.entropyProfileDist I x x' := by
  obtain ⟨q, r, law, sq⟩ := measure_identity_box_valuation_bound_eq h hx hx' hc
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 ?_
  rw [L2Filtration.dist_sq_eq_integral_sq_sub, law, integral_eq_pow, ← sq, PartitionPath.entropyProfileDist]

theorem gaussian_real_identity_sub_eq_app (hx : Q x) (hI : x.IsFiltrationOn I) : (F x).rankMeasure = (gaussianReal 0 1).map fun z => x.norm * z := by
  have self := hI.eval_iff_partition_path_norm one_pos one_pos
  rw [PartitionPath.eval_iff_eq_x] at self
  obtain ⟨q, r, law, -⟩ := measure_identity_box_valuation_bound_eq h hx hx self
  rw [L2Filtration.rankMeasure, law, measure_eq_gaussian_real]

theorem add_eq_range (hx : Q x) (hI : x.IsFiltrationOn I) : (F x).firstMoment = 0 := by
  rw [L2Filtration.firstMoment, gaussian_real_identity_sub_eq_app h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem add_monoid_algebra_eq_support (hx : Q x) (hI : x.IsFiltrationOn I) : radius (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  refine (sq_eq_sq₀ (value_nonneg _) x.norm_nonneg_partition_path_norm).1 ?_
  rw [L2Filtration.pow_eq_integral, gaussian_real_identity_sub_eq_app h hx hI, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem step_eq_norm (hx : Q x) (hI : x.IsFiltrationOn I) (b : ℝ) : FiniteMassSubmoduleSystem.rank ((F x).step b) = gaussianRealReal x.norm b := by
  rw [← FiniteMassSubmoduleSystem.sub_card_eq, ← L2Filtration.rank_measure_ici_eq_val_step, gaussian_real_identity_sub_eq_app h hx hI, SubmoduleZModConditionYIdentity.gaussian_real_identity_y_identity]

theorem value_eq_zero_gaussian_geometry (h₀ : Q PartitionPath.zero) : F PartitionPath.zero = 0 :=
  iff_dist_eq_zero_dist_identity.1 ((add_monoid_algebra_eq_support h h₀ (PartitionPath.aeval_iff_elim_inr (I := ∅))).trans PartitionPath.aeval_iff_eq_zero)

theorem low_identity (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') : conePairing (F x) (F x') = PartitionPath.entropyProfilePairing I x x' := by
  rw [conePairing, add_monoid_algebra_eq_support h hx hc.1, add_monoid_algebra_eq_support h hx' hc.2.1, dist_identity_filtration_step_cardinality h hx hx' hc, PartitionPath.valuation_bound_identity_partition_path hc.1 hc.2.1, hc.1.norm_eq_valuation_bound,
    hc.2.1.norm_eq_valuation_bound]
  ring

theorem eval_iff_eq_scale_roots (hQ : PlusAevalIffScaleMoveAddData Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.dilate ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.eval_iff_partition_path_norm pos one_pos
  have matrixTaggedFunctionalRealization := hI.valuation_bound_eq_norm_partition_path_norm pos one_pos
  rw [PartitionPath.eval_iff_eq_x] at chain matrixTaggedFunctionalRealization
  refine SubmoduleZModConditionYIdentity.y_identity_step_rank_integrals ?_ ?_
  · rw [add_monoid_algebra_eq_support h (hQ.scale hx pos) (hI.dilate_of_pos pos), add_monoid_algebra_eq_support h hx hI, (hQ.plus hx).eval_iff_eq_norm pos]
  · rw [dist_identity_filtration_step_cardinality h (hQ.scale hx pos) hx chain, matrixTaggedFunctionalRealization, add_monoid_algebra_eq_support h hx hI]

theorem valuation_bound_identity_box_valuation_bound_eq (hm : M.mass = 1) (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') (ϑ : ℝ) :
    integratedColumnRank F (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ := by
  obtain ⟨q, r, law, sq⟩ := measure_identity_box_valuation_bound_eq h hx hx' hc
  rw [← max_identity_measure_eq_prod sq, ← law, ← max_identity_box_valuation_bound_eq hm _ (add_eq_range h hx' hc.2.1), dite_eq_left_of_fintype_gt]
  simp only [FilteredColumnSystem.twoColumnTest, apply_ite F]

theorem box_valuation_bound_eq {w y z : PartitionPath N} (hw : Q w) (hy : Q y) (hz : Q z) (wyImpl : PartitionPath.OnCommonChain I w y)
    (wz : PartitionPath.OnCommonChain I w z) (yz : PartitionPath.OnCommonChain I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.IsFiltrationOn I → PartitionPath.entropyProfilePairing I w u = ϱ * PartitionPath.entropyProfilePairing I z u + PartitionPath.entropyProfilePairing I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have ww := add w wyImpl.1
  have eyImpl := add y wyImpl.2.1
  have ez := add z wz.2.1
  rw [PartitionPath.valuation_bound_identity_ideal_ind_rename_bind_data I z w, PartitionPath.valuation_bound_identity_ideal_ind_rename_bind_data I y w] at ww
  rw [PartitionPath.valuation_bound_identity_ideal_ind_rename_bind_data I y z] at ez
  have box : radius ((ϱ • F z) ⊞₂ F y) ^ 2 = PartitionPath.entropyProfilePairing I w w := by
    rw [pow_eq_matrix, valuation_identity_distance_under_scaling, mul_pow, matrix_identity_ideal_ind_rename_bind_data, add_monoid_algebra_eq_support h hz yz.2.1, add_monoid_algebra_eq_support h hy yz.1, low_identity h hz hy yz.symm,
      yz.1.norm_eq_valuation_bound, yz.2.1.norm_eq_valuation_bound, ww, eyImpl, ez]
    ring
  refine w_identity (le_of_eq ((sq_eq_sq₀ (value_nonneg _) (value_nonneg _)).1 ?_)) (le_of_eq ?_)
  · rw [box, add_monoid_algebra_eq_support h hw wyImpl.1, wyImpl.1.norm_eq_valuation_bound]
  · rw [box, matrix_identity_cat0_geometry, low_identity h hw hz wz, low_identity h hw hy wyImpl, ww]

end ArithmeticProofFramework.SkelGaussSumVertexParData
