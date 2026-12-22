-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ElimDistinctLeP
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.AckMembershipIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

abbrev MatrixCarrierDualNumberFilterCondition (I : Finset BinaryIndex) : Type := {x : PartitionPath BinaryIndex // TagCondition I x}
abbrev MatrixMatrixCarrierCarrier (I : Finset BinaryIndex) : Type := {p : PartitionPath BinaryIndex × ℝ // TagCondition I p.1 ∧ 0 < valuationBoundAevalIff I p.1}
abbrev SubmoduleFinrankBoundConditionDualNumberFilterCondition (I : Finset BinaryIndex) : Type := MatrixCarrierDualNumberFilterCondition I ⊕ MatrixMatrixCarrierCarrier I

open Classical in
def extendCond (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : SubmoduleFinrankBoundConditionDualNumberFilterCondition I := .inl (if h : TagCondition I x then ⟨x, h⟩ else ⟨PartitionPath.zero, aeval_iff_value_nonneg I⟩)

open Classical in
def inrExtendCondDualNumberFilterCondition (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (b : ℝ) : SubmoduleFinrankBoundConditionDualNumberFilterCondition I :=
  if h : TagCondition I x ∧ 0 < valuationBoundAevalIff I x then .inr ⟨(x, b), h⟩ else extendCond I PartitionPath.zero

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex}

theorem extend_cond_eq_extend (hx : TagCondition I x) : extendCond I x = .inl ⟨x, hx⟩ := by rw [extendCond, dite_eq_left hx]

theorem inr_identity_dual_number_filter_condition (hx : TagCondition I x) (hσ : 0 < valuationBoundAevalIff I x) (b : ℝ) : inrExtendCondDualNumberFilterCondition I x b = .inr ⟨(x, b), hx, hσ⟩ :=
  dite_eq_left (And.intro hx hσ)

abbrev ValuationBoundUltrafilterCarrier : Type := ℕ × ℕ × ℕ
abbrev valuationBoundDualNumberFilterCondition : Ultrafilter ValuationBoundUltrafilterCarrier := isHomogeneousEqMatrix elimDistinct (isHomogeneousEqMatrix elimDistinct elimDistinct)
abbrev dualNumberDualNumberFilterCondition : Ultrafilter (ℕ × ValuationBoundUltrafilterCarrier) := isHomogeneousEqMatrix elimDistinct valuationBoundDualNumberFilterCondition

theorem valuation_bound_filter_planar_tensor_families {p : ValuationBoundUltrafilterCarrier → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), p (n, Ξ, j)) : ∀ᶠ σ in (valuationBoundDualNumberFilterCondition : Filter ValuationBoundUltrafilterCarrier), p σ :=
  filter_iff_ultrafilter_rec.2 ((h.filter_mono elim_distinct_le_at_top_ack_membership_identity).mono fun _ hn => filter_iff_ultrafilter_rec.2 (hn.filter_mono elim_distinct_le_at_top_ack_membership_identity))

theorem dual_number_filter_planar_tensor_families {p : ℕ × ValuationBoundUltrafilterCarrier → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)), p z :=
  filter_iff_ultrafilter_rec.2 (Eventually.of_forall fun m => valuation_bound_filter_planar_tensor_families (h m))

theorem tendsto_gt_valuation_bound_planar_tensor_families : Tendsto (fun σ : ValuationBoundUltrafilterCarrier => σ.2.2) valuationBoundDualNumberFilterCondition elimDistinct :=
  (tendsto_filter_ack_membership_identity elimDistinct elimDistinct).comp (tendsto_filter_ack_membership_identity elimDistinct (isHomogeneousEqMatrix elimDistinct elimDistinct))

theorem tendsto_gt_dual_number : Tendsto (fun z : ℕ × ValuationBoundUltrafilterCarrier => z.2.2.2) dualNumberDualNumberFilterCondition elimDistinct :=
  tendsto_gt_valuation_bound_planar_tensor_families.comp (tendsto_filter_ack_membership_identity elimDistinct valuationBoundDualNumberFilterCondition)

theorem tendsto_gt_valuation_bound_dual_number_filter_condition : Tendsto (fun σ : ValuationBoundUltrafilterCarrier => σ.2.2) valuationBoundDualNumberFilterCondition atTop := tendsto_gt_valuation_bound_planar_tensor_families.mono_right elim_distinct_le_at_top_ack_membership_identity

theorem tendsto_gt_dual_number_dual_number_filter_condition : Tendsto (fun z : ℕ × ValuationBoundUltrafilterCarrier => z.2.2.2) dualNumberDualNumberFilterCondition atTop :=
  tendsto_gt_dual_number.mono_right elim_distinct_le_at_top_ack_membership_identity

theorem dual_number_filter_dual_number_filter_condition (I : Finset BinaryIndex) : ∀ᶠ z in (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)), #I ≤ z.2.2.2 :=
  tendsto_gt_dual_number_dual_number_filter_condition.eventually (eventually_ge_atTop #I)

theorem add_mem_ioc (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (le_add_of_nonneg_left m.cast_nonneg) (by positivity)⟩

def cMFieldPropertiesFlat (F : Flat) (I : Finset BinaryIndex) (p : MatrixMatrixCarrierCarrier I) (σ : ValuationBoundUltrafilterCarrier) : MvPolynomialMatrix (UniformDyadicSample I σ.2.2) :=
  cMFieldProperties F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def eval_eq_zero_isomorphic (F : Flat) (I : Finset BinaryIndex) : SubmoduleFinrankBoundConditionDualNumberFilterCondition I → ∀ z : ℕ × ValuationBoundUltrafilterCarrier, MvPolynomialMatrix (UniformDyadicSample I z.2.2.2)
  | .inl y, z => cMFieldPropertiesUltrafilterRec I z.2.2.2 y
  | .inr p, z => injectiveEqAlgebraMap (cMFieldPropertiesFlat F I) p z

def cMFieldPropertiesDualNumberFilterCondition (F : Flat) (I : Finset BinaryIndex) (c : SubmoduleFinrankBoundConditionDualNumberFilterCondition I) (z : ℕ × ValuationBoundUltrafilterCarrier) : MvPolynomialMatrix (UniformDyadicSample I z.2.2.2) := (eval_eq_zero_isomorphic F I c z).matrixGeneralLinearGroup

theorem extend_cond_identity (hx : TagCondition I x) (z : ℕ × ValuationBoundUltrafilterCarrier) : eval_eq_zero_isomorphic F I (extendCond I x) z = cMFieldPropertiesUltrafilterRec I z.2.2.2 x := by
  rw [extend_cond_eq_extend hx, eval_eq_zero_isomorphic]

theorem extend_cond_eqv (hx : TagCondition I x) (z : ℕ × ValuationBoundUltrafilterCarrier) : (cMFieldPropertiesDualNumberFilterCondition F I (extendCond I x) z).Eqv (cMFieldPropertiesUltrafilterRec I z.2.2.2 x) := by
  rw [cMFieldPropertiesDualNumberFilterCondition, extend_cond_identity hx]
  exact eqv_in_proof_eqv_eval_iff

theorem extend_cond_aeval_iff (z : ℕ × ValuationBoundUltrafilterCarrier) : (eval_eq_zero_isomorphic F I (extendCond I PartitionPath.zero) z).MvPolynomialLenData := by
  rw [extend_cond_identity (aeval_iff_value_nonneg I)]
  exact aeval_iff_eqv_eval_iff

theorem extend_cond_aeval_iff_dual_number_filter_condition (z : ℕ × ValuationBoundUltrafilterCarrier) : (cMFieldPropertiesDualNumberFilterCondition F I (extendCond I PartitionPath.zero) z).MvPolynomialLenData := eqv_e_eqv (extend_cond_aeval_iff z)

theorem e_identity_eq (c : SubmoduleFinrankBoundConditionDualNumberFilterCondition I) (z : ℕ × ValuationBoundUltrafilterCarrier) : (cMFieldPropertiesDualNumberFilterCondition F I c z).matrixGeneralLinearGroup = eval_eq_zero_isomorphic F I c z := e_identity_ack_membership_identity _

theorem valuation_bound_filter_dual_number_filter_condition : IdealMembershipCondition (valuationBoundDualNumberFilterCondition : Filter ValuationBoundUltrafilterCarrier) (cMFieldPropertiesFlat F I) := fun p =>
  ⟨3, valuation_bound_filter_planar_tensor_families (Eventually.of_forall fun n => Eventually.of_forall fun Ξ =>
    ((ideal_membership_le_add (add_mem_ioc n).1.le Ξ).filter_mono elim_distinct_le_at_top_ack_membership_identity).mono fun _ hj =>
      hj.trans (by linarith [(add_mem_ioc n).2]))⟩

theorem dual_number_filter : TendstoIdealMembershipCondition (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)) (eval_eq_zero_isomorphic F I)
  | .inl y => (tendsto_gt_at_top_eqv_eval_iff I y).comp tendsto_gt_dual_number_dual_number_filter_condition
  | .inr p => valuation_bound_filter_dual_number_filter_condition.arithmetic_effective_form_ioc_eval_iff_condition p

theorem dual_number_filter_tendsto_ideal_membership_condition : TendstoIdealMembershipCondition (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)) (cMFieldPropertiesDualNumberFilterCondition F I) := fun c => by
  simpa only [cMFieldPropertiesDualNumberFilterCondition, MvPolynomialMatrix.i_sup_congr_euclidean_space_eq] using dual_number_filter c

theorem inr_nonpos (hF : F.IsPositivelyHomogeneous) (p : MatrixMatrixCarrierCarrier I) :
    ∀ᶠ z in (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)), (eval_eq_zero_isomorphic F I (.inr p) z).mvPolynomialIteFalseRify F ≤ 0 :=
  (dual_number_filter_dual_number_filter_condition I).mono fun z hz => (eval_iff_eq_zero hF (add_mem_ioc z.1).1.le _ hz).le

theorem dual_number_bound (hF : F.IsPositivelyHomogeneous) (k : SubmoduleFinrankBoundConditionDualNumberFilterCondition I) : ∃ y, TagCondition I y ∧ ∀ᶠ z in (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)),
    ∀ u, (evalEqZero 1 (eval_eq_zero_isomorphic F I k z) u).ex F 1 ≤ (evalEqZero 1 (cMFieldPropertiesUltrafilterRec I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, Eventually.of_forall fun _ _ => le_rfl⟩
  · refine ⟨PartitionPath.zero, aeval_iff_value_nonneg I, (inr_nonpos hF p).mono fun z hz u => (shift_unfold_le one_pos hz u).trans ?_⟩
    exact (le_antisymm_matrix_eq one_pos aeval_iff_eqv_eval_iff (eqv_in_proof_mv_polynomial_matrix u)).ge

theorem dual_number_le_b (hm : ExpMulCondition F F') (hF : F.IsPositivelyHomogeneous) (hF' : F'.IsPositivelyHomogeneous) (c k : SubmoduleFinrankBoundConditionDualNumberFilterCondition I) :
    ∃ B : ℝ, ∀ᶠ z in (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)), (evalEqZero 1 (eval_eq_zero_isomorphic F I k z) (cMFieldPropertiesDualNumberFilterCondition F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := dual_number_bound hF k
  obtain ⟨x, hx, hc⟩ := dual_number_bound hF' c
  obtain ⟨B, hB⟩ := at_top_le_b F' hy hx one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendsto_gt_dual_number_dual_number_filter_condition.eventually hB] with z hk hc hB
  calc (evalEqZero 1 (eval_eq_zero_isomorphic F I k z) (cMFieldPropertiesDualNumberFilterCondition F' I c z)).ex F 1
      ≤ (evalEqZero 1 (cMFieldPropertiesUltrafilterRec I z.2.2.2 y) (eval_eq_zero_isomorphic F' I c z).matrixGeneralLinearGroup).ex F 1 := hk _
    _ = (evalEqZero 1 (eval_eq_zero_isomorphic F' I c z) (cMFieldPropertiesUltrafilterRec I z.2.2.2 y).matrixGeneralLinearGroup).ex F' 1 := transpose_identity_matrix_eq hm _ _
    _ ≤ (evalEqZero 1 (cMFieldPropertiesUltrafilterRec I z.2.2.2 x) (cMFieldPropertiesUltrafilterRec I z.2.2.2 y).matrixGeneralLinearGroup).ex F' 1 := hc _
    _ = (evalEqZero 1 (cMFieldPropertiesUltrafilterRec I z.2.2.2 x) (cMFieldPropertiesUltrafilterRec I z.2.2.2 y)).ex F' 1 := le_antisymm_matrix_eq one_pos (eqv_in_proof_mv_polynomial_matrix _) eqv_in_proof_eqv_eval_iff
    _ ≤ B := hB

abbrev DualNumberFilterCondition (F F' : Flat) (I : Finset BinaryIndex) (r : CardMonoCondition (SubmoduleFinrankBoundConditionDualNumberFilterCondition I) (SubmoduleFinrankBoundConditionDualNumberFilterCondition I)) : Prop :=
  TagMatrixConditionKroneckerTrace F (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)) 1 (cMFieldPropertiesDualNumberFilterCondition F' I) (eval_eq_zero_isomorphic F I) r

theorem exists_dual_number_one_pos (hm : ExpMulCondition F F') (hF : F.IsPositivelyHomogeneous) (hF' : F'.IsPositivelyHomogeneous) (I : Finset BinaryIndex) :
    ∃ r, DualNumberFilterCondition F F' I r ∧ r.LocSubmoduleConditionScalarSubmoduleMaps :=
  exists_data_at_to_nn_real F dualNumberDualNumberFilterCondition one_pos _ _ dual_number_filter_tendsto_ideal_membership_condition dual_number_filter (dual_number_le_b hm hF hF')

theorem DualNumberFilterCondition.matrix_general_linear_group (hm : ExpMulCondition F F') {r : CardMonoCondition (SubmoduleFinrankBoundConditionDualNumberFilterCondition I) (SubmoduleFinrankBoundConditionDualNumberFilterCondition I)} (h : DualNumberFilterCondition F F' I r) :
    DualNumberFilterCondition F' F I r.matrixGeneralLinearGroup := by
  have h' : TagMatrixConditionKroneckerTrace F' (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)) 1 (cMFieldPropertiesDualNumberFilterCondition F I) (fun c z => (cMFieldPropertiesDualNumberFilterCondition F' I c z).matrixGeneralLinearGroup) r.matrixGeneralLinearGroup :=
    TagMatrixConditionKroneckerTrace.matrix_general_linear_group hm @h
  rwa [funext₂ e_identity_eq] at h'

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
