-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Target

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {F F' : Flat} {I I' : Finset BinaryIndex} {r : CardMonoCondition (SubmoduleFinrankBoundConditionDualNumberFilterCondition I × SubmoduleFinrankBoundConditionDualNumberFilterCondition I') (SubmoduleFinrankBoundConditionDualNumberFilterCondition I × SubmoduleFinrankBoundConditionDualNumberFilterCondition I')}

abbrev DualNumberFilterConditionAdjoinIdentity (F F' : Flat) (I I' : Finset BinaryIndex) (r : CardMonoCondition (SubmoduleFinrankBoundConditionDualNumberFilterCondition I × SubmoduleFinrankBoundConditionDualNumberFilterCondition I') (SubmoduleFinrankBoundConditionDualNumberFilterCondition I × SubmoduleFinrankBoundConditionDualNumberFilterCondition I')) : Prop :=
  TagMatrixConditionKroneckerTrace F (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)) 1 (fun c z => (cMFieldPropertiesDualNumberFilterCondition F' I c.1 z).mul (cMFieldPropertiesDualNumberFilterCondition F' I' c.2 z))
    (fun k z => (eval_eq_zero_isomorphic F I k.1 z).mul (eval_eq_zero_isomorphic F I' k.2 z)) r

theorem max_identity_max_self_gt {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {u' : C' → ∀ σ, MvPolynomialMatrix (ℬ σ)} (h : TendstoIdealMembershipCondition 𝒰 u) (h' : TendstoIdealMembershipCondition 𝒰 u') :
    TendstoIdealMembershipCondition 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [MvPolynomialMatrix.max_identity_comap_submodule, max_self] using (h c.1).max (h' c.2)

theorem exists_dual_number_one_pos_adjoin_identity (hm : ExpMulCondition F F') (hF : F.IsPositivelyHomogeneous) (hF' : F'.IsPositivelyHomogeneous) (I I' : Finset BinaryIndex) :
    ∃ r, DualNumberFilterConditionAdjoinIdentity F F' I I' r ∧ r.LocSubmoduleConditionScalarSubmoduleMaps := by
  refine exists_data_at_to_nn_real F dualNumberDualNumberFilterCondition one_pos _ _ (max_identity_max_self_gt dual_number_filter_tendsto_ideal_membership_condition dual_number_filter_tendsto_ideal_membership_condition)
    (max_identity_max_self_gt dual_number_filter dual_number_filter) fun c k => ?_
  obtain ⟨B, hB⟩ := dual_number_le_b hm hF hF' c.1 k.1
  obtain ⟨B', hB'⟩ := dual_number_le_b hm hF hF' c.2 k.2
  refine ⟨B * B', ?_⟩
  filter_upwards [hB, hB'] with z hB hB'
  rw [mul_identity_planar_tensor_families]
  exact mul_le_mul hB hB' (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F 1 _) ((KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F 1 _).trans hB)

theorem DualNumberFilterConditionAdjoinIdentity.matrix_general_linear_group (hm : ExpMulCondition F F') (h : DualNumberFilterConditionAdjoinIdentity F F' I I' r) : DualNumberFilterConditionAdjoinIdentity F' F I I' r.matrixGeneralLinearGroup := by
  have h' : TagMatrixConditionKroneckerTrace F' (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)) 1 (fun k z => ((eval_eq_zero_isomorphic F I k.1 z).mul (eval_eq_zero_isomorphic F I' k.2 z)).matrixGeneralLinearGroup)
      (fun c z => ((cMFieldPropertiesDualNumberFilterCondition F' I c.1 z).mul (cMFieldPropertiesDualNumberFilterCondition F' I' c.2 z)).matrixGeneralLinearGroup) r.matrixGeneralLinearGroup := TagMatrixConditionKroneckerTrace.matrix_general_linear_group hm @h
  simp only [eqv_eq_ack_membership_identity, e_identity_eq] at h'
  exact @h'

theorem DualNumberFilterConditionAdjoinIdentity.extend_cond_aeval_iff_adjoin_identity (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterConditionAdjoinIdentity F F' I I' r) {x : PartitionPath BinaryIndex} (hx : TagCondition I x)
    (hσ : 0 < valuationBoundAevalIff I x) (b : ℝ) (k : SubmoduleFinrankBoundConditionDualNumberFilterCondition I') : r.TagMatrixConditionTagPreorder (inrExtendCondDualNumberFilterCondition I x b, k) (extendCond I PartitionPath.zero, k) := by
  rw [inr_identity_dual_number_filter_condition hx hσ]
  exact TagMatrixConditionKroneckerTrace.extend_cond_aeval_iff_adjoin_identity F one_pos @h dual_number_filter (Eventually.of_forall fun z => (extend_cond_aeval_iff z).2) (inr_nonpos hF _) k

theorem DualNumberFilterConditionAdjoinIdentity.extend_cond_aeval_iff_planar_tensor_families (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterConditionAdjoinIdentity F F' I I' r) {x : PartitionPath BinaryIndex} (hx : TagCondition I' x)
    (hσ : 0 < valuationBoundAevalIff I' x) (b : ℝ) (k : SubmoduleFinrankBoundConditionDualNumberFilterCondition I) : r.TagMatrixConditionTagPreorder (k, inrExtendCondDualNumberFilterCondition I' x b) (k, extendCond I' PartitionPath.zero) := by
  rw [inr_identity_dual_number_filter_condition hx hσ]
  exact TagMatrixConditionKroneckerTrace.extend_cond_aeval_iff_planar_tensor_families F one_pos @h dual_number_filter (Eventually.of_forall fun z => (extend_cond_aeval_iff z).2) (inr_nonpos hF _) k

theorem p_eq_q_adjoin_identity {S : Type} {𝒰 : Filter S} [𝒰.NeBot] {P Q : S → ℝ} {p q : ℝ} (hP : Tendsto P 𝒰 (𝓝 p))
    (hQ : Tendsto Q 𝒰 (𝓝 q)) (h : ∀ η > (1 : ℝ), ∀ᶠ σ in 𝒰, P σ ≤ η * Q σ ∧ Q σ ≤ η * P σ) : p = q := by
  have key : ∀ {p q : ℝ}, (∀ η > (1 : ℝ), p ≤ η * q) → p ≤ q := fun {p q} hpq => by
    have hlim : Tendsto (fun η : ℝ => η * q) (𝓝[>] 1) (𝓝 (1 * q)) :=
      (tendsto_id.mul_const q).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hpq)
  exact le_antisymm
    (key fun η hη => le_of_tendsto_of_tendsto hP (hQ.const_mul η) ((h η hη).mono fun _ h => h.1))
    (key fun η hη => le_of_tendsto_of_tendsto hQ (hP.const_mul η) ((h η hη).mono fun _ h => h.2))

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}
  {a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}

def adjoinIdentityPlanarTensorFamilies (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (adjoinIdentity 1 (fun k => (cMFieldPropertiesUltrafilterRec (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (cMFieldPropertiesUltrafilterRec (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def adjoinIdentityFlat (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (adjoinIdentity 1 (fun k => ((cMFieldPropertiesUltrafilterRec I j (b k).c.1).mul (cMFieldPropertiesUltrafilterRec I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((cMFieldPropertiesUltrafilterRec I j (a i).c.1).mul (cMFieldPropertiesUltrafilterRec I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2)
  (ha : ∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2)
include hb ha

theorem tendsto_gt_tag_adjoin_identity {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h₀ : TagMatrixConditionUltrafilterRec F r₀) : Tendsto (adjoinIdentityPlanarTensorFamilies F I I' b a m) elimDistinct
    (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  have h := h₀ (I ∪ I') (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ b)
    (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2
  exact h.congr fun _ => rfl

theorem DualNumberFilterConditionAdjoinIdentity.tendsto_gt_adjoin_identity_adjoin_identity (h : DualNumberFilterConditionAdjoinIdentity F F' I I' r) :
    Tendsto (fun z : ℕ × ValuationBoundUltrafilterCarrier => adjoinIdentityFlat F I I' b a m z.2.2.2) dualNumberDualNumberFilterCondition
      (𝓝 (r.N (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ b) (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => le_antisymm_eq one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, extend_cond_identity (hb k).1, extend_cond_identity (hb k).2, one_mul]
    exact eqv_in_proof_mv_polynomial_matrix _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqv_in_proof_ack_membership_identity (eqv_in_proof_planar_tensor_families (extend_cond_eqv (ha i).1 z) (extend_cond_eqv (ha i).2 z)) _

theorem adjoin_identity_bound_adjoin_identity (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    adjoinIdentityPlanarTensorFamilies F I I' b a m j ≤ η * adjoinIdentityFlat F I I' b a m j ∧ adjoinIdentityFlat F I I' b a m j ≤ η * adjoinIdentityPlanarTensorFamilies F I I' b a m j :=
  at_top_in_proof_sign_identity_witt_vector_condition F hd b a m hb ha hη

theorem DualNumberFilterConditionAdjoinIdentity.tag_identity_adjoin_identity {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : DualNumberFilterConditionAdjoinIdentity F F' I I' r) (h₀ : TagMatrixConditionUltrafilterRec F r₀)
    (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ b) (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hP := (tendsto_gt_tag_adjoin_identity m hb ha h₀).comp tendsto_gt_dual_number
  have hQ := DualNumberFilterConditionAdjoinIdentity.tendsto_gt_adjoin_identity_adjoin_identity m hb ha @h
  refine NNReal.coe_injective (p_eq_q_adjoin_identity hP hQ fun η hη => ?_).symm
  filter_upwards [tendsto_gt_dual_number_dual_number_filter_condition.eventually (adjoin_identity_bound_adjoin_identity (F := F) m hb ha hd hη)] with z hz
  rwa [Function.comp_apply]

end cover

theorem dual_number_filter_adjoin_identity (I I' : Finset BinaryIndex) :
    ∀ᶠ z in (dualNumberDualNumberFilterCondition : Filter (ℕ × ValuationBoundUltrafilterCarrier)), Nonempty (UniformDyadicSample I z.2.2.2) ∧ Nonempty (UniformDyadicSample I' z.2.2.2) :=
  ((dual_number_filter_dual_number_filter_condition I).mono fun _ => UniformDyadicSample.nonempty_of_is_pushforward).and ((dual_number_filter_dual_number_filter_condition I').mono fun _ => UniformDyadicSample.nonempty_of_is_pushforward)

theorem IndepCondition.h_f_exists_flat {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (S : IndepCondition F F' r₀) (hd : Disjoint I I') :
    Nonempty (MatrixTagMatrixData r₀ I I') := by
  obtain ⟨submoduleValuationSubring, hA, hsA⟩ := exists_dual_number_one_pos S.mirror S.evalDistinctAdjoinIdentity S.mirrorAdjoinIdentity I
  obtain ⟨arithmeticConstantTuple, hB, hsB⟩ := exists_dual_number_one_pos S.mirror S.evalDistinctAdjoinIdentity S.mirrorAdjoinIdentity I'
  obtain ⟨r, h, hs⟩ := exists_dual_number_one_pos_adjoin_identity S.mirror S.evalDistinctAdjoinIdentity S.mirrorAdjoinIdentity I I'
  have h' : DualNumberFilterConditionAdjoinIdentity F' F I I' r.matrixGeneralLinearGroup := DualNumberFilterConditionAdjoinIdentity.matrix_general_linear_group S.mirror @h
  exact ⟨{
    A := S.valuationEqAlgebraMap @hA hsA
    B := S.valuationEqAlgebraMap @hB hsB
    r := r
    matrixTagMatrixIccData := hs
    mul := TagMatrixConditionKroneckerTrace.mul F one_pos @hA @hB @h dual_number_filter_tendsto_ideal_membership_condition dual_number_filter dual_number_filter_tendsto_ideal_membership_condition dual_number_filter
      (dual_number_filter_adjoin_identity I I')
    agree := fun _ _ m hb ha => DualNumberFilterConditionAdjoinIdentity.tag_identity_adjoin_identity m hb ha @h S.mirrorInProof hd
    aeval_iff_evaluation_of_tags := fun _ b u hx hσ => PreorderMatrixColTagData.TagMatrixConditionTagPreorder.tag_transpose (DualNumberFilterConditionAdjoinIdentity.extend_cond_aeval_iff_adjoin_identity S.mirrorAdjoinIdentity @h' hx hσ (-b) u)
    aeval_iff_gaussian_models := fun _ b u hx hσ => PreorderMatrixColTagData.TagMatrixConditionTagPreorder.tag_transpose (DualNumberFilterConditionAdjoinIdentity.extend_cond_aeval_iff_planar_tensor_families S.mirrorAdjoinIdentity @h' hx hσ (-b) u)
    extend_cond_aeval_iff_adjoin_identity := fun _ b τ hx hσ => DualNumberFilterConditionAdjoinIdentity.extend_cond_aeval_iff_adjoin_identity S.evalDistinctAdjoinIdentity @h hx hσ b τ
    extend_cond_aeval_iff_planar_tensor_families := fun _ b τ hx hσ => DualNumberFilterConditionAdjoinIdentity.extend_cond_aeval_iff_planar_tensor_families S.evalDistinctAdjoinIdentity @h hx hσ b τ }⟩

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
