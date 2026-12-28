-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.AckMembershipIdentity

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem aeval_iff_identity_sub_bound (x : PartitionPath BinaryIndex) : aevalIffEvalIff x 0 = PartitionPath.zero := ite_eq_left le_rfl

theorem pow_identity_sub_bound (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : valuationBoundAevalIff I x ^ 2 = PartitionPath.entropyProfilePairing I x x :=
  Real.sq_sqrt (value_nonneg_value_eq_zero I x)

theorem aeval_iff_neg_zero (h : TagMatrixConditionUltrafilterRec F r) (hx : TagCondition I x)
    (one : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨PartitionPath.zero, 0⟩ ⟨aevalIffEvalIff x y, 0⟩ = Real.exp (y ^ 2 * valuationBoundAevalIff I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.matrixConvexHullPerimeters (fun _ : Unit => ⟨PartitionPath.zero, 0⟩)
      (fun o : Bool => if o then ⟨aevalIffEvalIff x y, β⟩ else ⟨PartitionPath.zero, 0⟩) = expMax (y * valuationBoundAevalIff I x) β 0) :
    FlatTendstoElimDistinctUltrafilter F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨PartitionPath.zero, 0⟩) (fun _ : Unit => ⟨aevalIffEvalIff x y, 0⟩) 1 (fun _ => aeval_iff_value_nonneg I)
      fun _ => hx.aeval_iff_eval_iff y).congr fun j => ?_
    simp only [neg_zero, one_point_identity_ack_membership_identity]
    rw [adjoin_identity_identity]
    exact le_antisymm_matrix_eq one_pos aeval_iff_eqv_eval_iff (eqv_in_proof_mv_polynomial_matrix _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨PartitionPath.zero, 0⟩) (fun o : Bool => if o then ⟨aevalIffEvalIff x y, β⟩ else ⟨PartitionPath.zero, 0⟩)
      (fun _ _ => 1) (fun _ => aeval_iff_value_nonneg I) fun o => ?_).congr fun j => le_antisymm_eq one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [aeval_iff_value_nonneg I, hx.aeval_iff_eval_iff y]
    · rw [neg_zero, one_point_identity_ack_membership_identity]
      exact aeval_iff_eqv_eval_iff
    · cases o
      · change ((cMFieldPropertiesUltrafilterRec I j PartitionPath.zero).up 0).MvPolynomialLenData
        rw [one_point_identity_ack_membership_identity]
        exact aeval_iff_eqv_eval_iff
      · exact eqv_in_proof_mv_polynomial_matrix _

theorem chain_gt (h0 : MatrixMoveTagData r) (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition r (fun _ : Bool => aevalIffEvalIff x) (fun _ : Bool => aevalIffEvalIff x) fun _ _ => PartitionPath.entropyProfilePairing I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.value_nonneg_matrix

theorem chain_gt_pow_identity_sub_bound (h : TagMatrixConditionUltrafilterRec F r) (h0 : MatrixMoveTagData r) (hx : TagCondition I x) : FlatTendstoElimDistinctUltrafilter F I x := by
  have hf := chain_gt h0 hx
  refine aeval_iff_neg_zero h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.ack_membership_eq_exp (fun _ => aeval_iff_identity_sub_bound x) (fun _ => aeval_iff_identity_sub_bound x) true hy, pow_identity_sub_bound, sub_zero, zero_add]
  · exact hf.matrix_eq_mul_below_kill_ack_membership_kill_data (fun _ => aeval_iff_identity_sub_bound x) (fun _ => aeval_iff_identity_sub_bound x) true hy β 0

theorem chain_gt_pow_identity (hm : ExpMulCondition F F') (h : TagMatrixConditionUltrafilterRec F r) (h0 : MatrixMoveTagData r) (hx : TagCondition I x) : FlatTendstoElimDistinctUltrafilter F' I x := by
  have hf := chain_gt h0 hx
  refine aeval_iff_neg_zero (h.matrix_general_linear_group hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [ack_membership_identity, hf.ack_membership_eq_exp_below_kill_ack_membership_kill_data (fun _ => aeval_iff_identity_sub_bound x) (fun _ => aeval_iff_identity_sub_bound x) true hy, pow_identity_sub_bound, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.matrix_eq_mul_tagged_functional_realization (fun _ => aeval_iff_identity_sub_bound x) (fun _ => aeval_iff_identity_sub_bound x) true hy β 0)
    refine congrArg NNReal.toReal ((r.tag_identity _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.existsCharZeroIsAlgClosed]

theorem sub_bound_planar_tensor_families {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussianRealRealTaggedFunctionalRealization σ b ≤ 1 - gaussianRealRealTaggedFunctionalRealization σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : gaussianRealRealTaggedFunctionalRealization σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), gaussianRealRealTaggedFunctionalRealization]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc gaussianRealRealTaggedFunctionalRealization σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - gaussianRealRealTaggedFunctionalRealization σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, gaussianRealRealTaggedFunctionalRealization]

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
