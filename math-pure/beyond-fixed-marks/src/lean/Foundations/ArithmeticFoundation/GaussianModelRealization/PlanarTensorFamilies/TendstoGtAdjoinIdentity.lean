-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.CardLeN

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem valuation_bound_filter (I : Finset BinaryIndex) : ∀ᶠ j in (elimDistinct : Filter ℕ), Nonempty (UniformDyadicSample I j) :=
  ((eventually_ge_atTop #I).mono fun _ => UniformDyadicSample.nonempty_of_is_pushforward).filter_mono Nat.hyperfilter_le_atTop

theorem value_ne_zero_tendsto_gt_adjoin_identity [Nonempty (UniformDyadicSample I j)] (x : PartitionPath BinaryIndex) : ∃ ω, (cMFieldPropertiesUltrafilterRec I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (UniformDyadicSample I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (cMFieldPropertiesUltrafilterRec I j x).T ω (Option.rec ω fun e => ω.lab (x e)) = 0 := congrFun h _
  simp [cMFieldPropertiesUltrafilterRec, cMFieldPropertiesPlanarTensorFamilies] at h1

theorem tendsto_gt_eval_iff (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((cMFieldPropertiesUltrafilterRec I j x).evalIff a).idealMembership) atTop (𝓝 0) := by
  simpa only [MvPolynomialMatrix.eval_iff_eq_mul_planar_tensor_families _ ha, mul_zero] using (tendsto_gt_at_top_eqv_eval_iff I x).const_mul a

theorem tendsto_gt_eval_iff_planar_tensor_families (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) ((cMFieldPropertiesUltrafilterRec I j x).evalIff (s * a))).ex F s) elimDistinct
      (𝓝 (Real.exp (a ^ 2 * valuationBoundAevalIff I x ^ 2 / 2))) := by
  refine (hvImpl.one a ha).congr fun j => ?_
  have h := KroneckerMapTraceEnd.eval_iff_identity_exp_mul_refl_trans_gen F (G := 1) hF (evalEqZero 1 (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) ((cMFieldPropertiesUltrafilterRec I j x).evalIff a)) hs
  rw [← eval_iff_identity_eval_iff_bound, eval_iff_identity_eval_iff, eval_iff_identity, mul_one] at h
  rw [h]
  exact le_antisymm (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_in_proof_comap_submodule (MvPolynomialMatrix.ZXCondition.refl_impl _) (eqv_eval_iff hx ha).1) one_pos)
    (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_in_proof_comap_submodule (MvPolynomialMatrix.ZXCondition.refl_impl _) (eqv_eval_iff hx ha).2) one_pos)

theorem tendsto_gt_eval_iff_tendsto_gt_adjoin_identity (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) ((cMFieldPropertiesUltrafilterRec I j x).evalIff (s * a))).zModMaskRightNeZeroOfMul F) elimDistinct
      (𝓝 (s * (a ^ 2 * valuationBoundAevalIff I x ^ 2 / 2))) := by
  have h := ((tendsto_gt_eval_iff_planar_tensor_families hF hx hvImpl hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((valuation_bound_filter I).mono fun j hj => ?_)
  beta_reduce
  rw [exp_identity_eval_iff_bound F (value_ne_zero_eval_iff_bound s (by exact value_ne_zero_tendsto_gt_adjoin_identity x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']

theorem tendsto_gt_adjoin_identity (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (β : ℝ) : Tendsto (fun j => (adjoinIdentityCardLeN s ((cMFieldPropertiesUltrafilterRec I j x).evalIff (s * a)) (s * β)).ex F s) elimDistinct
      (𝓝 (expMax (a * valuationBoundAevalIff I x) β 0)) := by
  refine (hvImpl.two a ha β).congr fun j => ?_
  have h := eval_iff_identity_comap_submodule F hF hs 1 1 (fun _ : Unit => MvPolynomialMatrix.sub_polynomial_matrix_congruence _)
    (fun o : Bool => if o then ((cMFieldPropertiesUltrafilterRec I j x).evalIff a).up β else MvPolynomialMatrix.sub_polynomial_matrix_congruence _) fun _ _ => 1
  simp only [apply_ite (MvPolynomialMatrix.evalIff · s), eval_iff_identity_eval_iff, eval_iff_identity_planar_tensor_families, eval_iff_identity, mul_one] at h
  rw [adjoinIdentityCardLeN, h]
  refine le_antisymm (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_comap_submodule (fun _ => MvPolynomialMatrix.ZXCondition.refl_impl _) (fun o => ?_) _) one_pos)
    (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_comap_submodule (fun _ => MvPolynomialMatrix.ZXCondition.refl_impl _) (fun o => ?_) _) one_pos)
  · cases o
    · exact MvPolynomialMatrix.ZXCondition.refl_impl _
    · exact (eqv_eval_iff hx ha).1.up le_rfl
  · cases o
    · exact MvPolynomialMatrix.ZXCondition.refl_impl _
    · exact (eqv_eval_iff hx ha).2.up le_rfl

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
