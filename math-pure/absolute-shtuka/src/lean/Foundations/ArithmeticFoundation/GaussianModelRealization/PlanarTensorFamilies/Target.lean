-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.CardElim
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.DualNumberFilterCondition
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.SubBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {r : CardMonoCondition (SubmoduleFinrankBoundConditionDualNumberFilterCondition I) (SubmoduleFinrankBoundConditionDualNumberFilterCondition I)}

theorem DualNumberFilterCondition.tag_identity_adjoin_identity {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : DualNumberFilterCondition F F' I r) (h₀ : TagMatrixConditionUltrafilterRec F r₀)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) :
    r.N (Tag.map (extendCond I) ∘ b) (Tag.map (extendCond I) ∘ a) m = r₀.N b a m := by
  refine NNReal.coe_injective (tendsto_nhds_unique (h _ _ m) (((h₀ I b a m hb ha).comp tendsto_gt_dual_number).congr
    fun z => le_antisymm_eq one_pos (fun k => ?_) (fun i => ?_) m))
  · simp only [Function.comp, Tag.map, extend_cond_identity (hb k), one_mul]
    exact eqv_in_proof_mv_polynomial_matrix _
  · simp only [Function.comp, Tag.map, one_mul]
    exact eqv_in_proof_ack_membership_identity (eqv_in_proof (extend_cond_eqv (ha i) z)) _

theorem DualNumberFilterCondition.inr_extend_cond (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterCondition F F' I r) (p : MatrixMatrixCarrierCarrier I) :
    r.TagMatrixConditionTagPreorder (.inr p) (extendCond I PartitionPath.zero) :=
  TagMatrixConditionKroneckerTrace.inr_extend_cond F one_pos @h dual_number_filter (Eventually.of_forall fun z => (extend_cond_aeval_iff z).2) (inr_nonpos hF p)

theorem DualNumberFilterCondition.inr_extend_cond_target (hm : ExpMulCondition F F') (hF' : F'.IsPositivelyHomogeneous) (h : DualNumberFilterCondition F F' I r) (p : MatrixMatrixCarrierCarrier I) :
    r.TagMatrixCondition (.inr p) (extendCond I PartitionPath.zero) :=
  PreorderMatrixColTagData.TagMatrixConditionTagPreorder.tag_transpose (DualNumberFilterCondition.inr_extend_cond hF' (DualNumberFilterCondition.matrix_general_linear_group hm @h) p)

theorem DualNumberFilterCondition.tendsto_gt_log_target (h : DualNumberFilterCondition F F' I r) (p : MatrixMatrixCarrierCarrier I) (hx : TagCondition I x) :
    Tendsto (fun z : ℕ × ValuationBoundUltrafilterCarrier => (evalEqZero 1 (eval_eq_zero_isomorphic F I (.inr p) z) (cMFieldPropertiesUltrafilterRec I z.2.2.2 x)).ex F 1) dualNumberDualNumberFilterCondition
      (𝓝 (r.ackMembership ⟨.inr p, 0⟩ ⟨extendCond I x, 0⟩)) :=
  (TagMatrixConditionKroneckerTrace.ack_membership F @h _ _).congr fun z => le_antisymm_matrix_eq one_pos (eqv_in_proof_mv_polynomial_matrix _) (extend_cond_eqv hx z)

theorem p_lt_pow {ϑ p : ℝ} (hp : p < ϑ) : ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have hexpImpl : Tendsto (fun n : ℕ => 1 + (1 / (n + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hlim := (tendsto_const_nhds (x := ϑ)).rpow hexpImpl (Or.inr one_pos)
  rw [Real.rpow_one] at hlim
  exact hlim.eventually_const_lt hp

theorem DualNumberFilterCondition.target (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterCondition F F' I r) (hx : TagCondition I x) (hσ : 0 < valuationBoundAevalIff I x)
    (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (b : ℝ) :
    BelowKillAckMembershipKillDataTaggedFunctionalRealization r (extendCond I PartitionPath.zero) (fun y => extendCond I (aevalIffEvalIff x y)) (valuationBoundAevalIff I x) b (inrExtendCondDualNumberFilterCondition I x b) := by
  rw [inr_identity_dual_number_filter_condition hx hσ]
  refine ⟨DualNumberFilterCondition.inr_extend_cond hF @h _, fun y hy => le_of_forall_gt_imp_ge_of_dense fun p hp => ?_,
    le_of_forall_lt_imp_le_of_dense fun p hp => ?_⟩
  · exact le_of_tendsto (DualNumberFilterCondition.tendsto_gt_log_target @h _ (hx.aeval_iff_eval_iff y)) (dual_number_filter_planar_tensor_families fun m =>
      Eventually.of_forall fun n => elim_distinct_le_p hF hx hσ hvImpl (add_mem_ioc n).1 (add_mem_ioc m) hy hp)
  · rw [aeval_iff_identity_sub_bound]
    refine ge_of_tendsto (DualNumberFilterCondition.tendsto_gt_log_target @h _ (aeval_iff_value_nonneg I)) (dual_number_filter_planar_tensor_families fun m =>
      (p_lt_pow hp).mono fun n hn => ?_)
    filter_upwards [elim_distinct_le_eval_iff hF hx hσ hvImpl (add_mem_ioc n).1 (add_mem_ioc m) hn] with Ξ powerSeriesCoeffTarget
    filter_upwards [powerSeriesCoeffTarget] with j hj
    exact hj.trans_eq (le_antisymm_matrix_eq one_pos (eqv_in_proof_mv_polynomial_matrix _) (eqv_in_proof aeval_iff_eqv_eval_iff))

theorem below_kill {C R : Type} {r : CardMonoCondition C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ} (hσ : 0 < σ)
    (h : BelowKillAckMembershipKillDataTaggedFunctionalRealization r.matrixGeneralLinearGroup c₀ pr σ (-b) u) : BelowKillAckMembershipKillData r c₀ pr σ b u where
  below := PreorderMatrixColTagData.TagMatrixConditionTagPreorder.tag_transpose h.below
  kill y hy := by simpa only [ack_membership_identity, mul_neg] using h.kill y hy
  mass := (sub_bound_planar_tensor_families hσ b).trans (h.mass.trans_eq (ack_membership_identity r _ _))

def cMFieldPropertiesTarget (F : Flat) (I : Finset BinaryIndex) : Option (MatrixMatrixCarrierCarrier I) → ∀ σ : ValuationBoundUltrafilterCarrier, MvPolynomialMatrix (UniformDyadicSample I σ.2.2)
  | none, _ => MvPolynomialMatrix.sub_polynomial_matrix_congruence _
  | some p, σ => (cMFieldPropertiesFlat F I p σ).matrixGeneralLinearGroup

def elimExtendCond (I : Finset BinaryIndex) (o : Option (MatrixMatrixCarrierCarrier I)) : SubmoduleFinrankBoundConditionDualNumberFilterCondition I := o.elim (extendCond I PartitionPath.zero) .inr

theorem valuation_bound_filter (I : Finset BinaryIndex) : ∀ᶠ σ in (valuationBoundDualNumberFilterCondition : Filter ValuationBoundUltrafilterCarrier), Nonempty (UniformDyadicSample I σ.2.2) :=
  (tendsto_gt_valuation_bound_dual_number_filter_condition.eventually (eventually_ge_atTop #I)).mono fun _ => UniformDyadicSample.nonempty_of_is_pushforward

theorem valuation_bound_filter_target : IdealMembershipCondition (valuationBoundDualNumberFilterCondition : Filter ValuationBoundUltrafilterCarrier) (cMFieldPropertiesTarget F I)
  | none => ⟨0, Eventually.of_forall fun _ => by simp [cMFieldPropertiesTarget, MvPolynomialMatrix.idealMembership, MvPolynomialMatrix.sub_polynomial_matrix_congruence]⟩
  | some p => by simpa only [cMFieldPropertiesTarget, MvPolynomialMatrix.i_sup_congr_euclidean_space_eq] using valuation_bound_filter_dual_number_filter_condition p

theorem valuation_bound_gt_cm_field_properties (hm : ExpMulCondition F F') (hF' : F'.IsPositivelyHomogeneous) :
    IocEvalIffCondition F (valuationBoundDualNumberFilterCondition : Filter ValuationBoundUltrafilterCarrier) (cMFieldPropertiesTarget F' I) fun (_ : Unit) σ => MvPolynomialMatrix.sub_polynomial_matrix_congruence (UniformDyadicSample I σ.2.2) := by
  refine fun c _ => ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_gt_valuation_bound_dual_number_filter_condition.eventually (eventually_ge_atTop #I)] with σ hσ
  have := UniformDyadicSample.nonempty_of_is_pushforward hσ
  rcases c with _ | p
  · exact (le_antisymm_matrix_eq one_pos (MvPolynomialMatrix.eval_iff_planar_tensor_families η) (MvPolynomialMatrix.eval_iff_planar_tensor_families η)).trans_le (one_identity_comap_submodule F zero_le_one 1).le
  · rw [cMFieldPropertiesTarget, ← eval_iff_identity_ack_membership_identity, transpose_identity_matrix_eq hm]
    refine (shift_unfold_le one_pos (eval_iff_eq_zero hF' hη.1.le _ hσ).le _).trans ?_
    exact (le_antisymm_matrix_eq one_pos (eqv_in_proof_mv_polynomial_matrix _) (eqv_e_eqv (MvPolynomialMatrix.eval_iff_planar_tensor_families η))).trans_le
      (one_identity_comap_submodule F' zero_le_one 1).le

theorem eqv_in_proof_target (c : Option (MatrixMatrixCarrierCarrier I)) (z : ℕ × ValuationBoundUltrafilterCarrier) :
    (cMFieldPropertiesDualNumberFilterCondition F I (elimExtendCond I c) z).Eqv (injectiveEqAlgebraMap (cMFieldPropertiesTarget F I) c z) := by
  rcases c with _ | p
  · exact eqv_e (extend_cond_aeval_iff_dual_number_filter_condition z) (eqv_in_proof (MvPolynomialMatrix.eval_iff_planar_tensor_families _))
  · rw [injectiveEqAlgebraMap, cMFieldPropertiesTarget, ← eval_iff_identity_ack_membership_identity]
    exact eqv_in_proof_mv_polynomial_matrix _

theorem DualNumberFilterCondition.extend_cond_eq_exp (hm : ExpMulCondition F F') (hF : F.IsPositivelyHomogeneous) (hF' : F'.IsPositivelyHomogeneous) (h : DualNumberFilterCondition F F' I r)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → SubmoduleFinrankBoundConditionDualNumberFilterCondition I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ∃ o, elimExtendCond I o = a i) :
    (r.N (fun _ : ρ => ⟨extendCond I PartitionPath.zero, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨extendCond I PartitionPath.zero, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨extendCond I PartitionPath.zero, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => elimExtendCond I (o i) := funext fun i => (ho i).symm
  set r' : CardMonoCondition (Option (MatrixMatrixCarrierCarrier I)) Unit :=
    r.pull (Tag.tagInProof (elimExtendCond I)) (Tag.tagInProof fun _ => extendCond I PartitionPath.zero) with hr'
  have hrk : TagMatrixConditionKroneckerTrace F (A := fun z : ℕ × ValuationBoundUltrafilterCarrier => UniformDyadicSample I z.2.2.2) dualNumberDualNumberFilterCondition 1 (injectiveEqAlgebraMap (cMFieldPropertiesTarget F' I))
      (fun _ _ => MvPolynomialMatrix.sub_polynomial_matrix_congruence _) r' :=
    TagMatrixConditionKroneckerTrace.congr F one_pos (TagMatrixConditionKroneckerTrace.pull F @h (elimExtendCond I) fun _ : Unit => extendCond I PartitionPath.zero)
      (fun c => Eventually.of_forall (eqv_in_proof_target c)) fun _ => Eventually.of_forall extend_cond_aeval_iff
  have hbelow : ∀ c, r'.TagMatrixCondition c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.tagInProof (elimExtendCond I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨elimExtendCond I c, t⟩ (Tag.map (elimExtendCond I) ∘ a) := fun c => funext fun o => by cases o <;> rfl
      simp only [hr', PreorderMatrixColTagData.pull, e]
      exact DualNumberFilterCondition.inr_extend_cond_target hm hF' @h p _ _ m t
  have hpure := elim_distinct_filter hF (valuation_bound_filter I) valuation_bound_filter_target (valuation_bound_gt_cm_field_properties hm hF') (c₀ := none)
    (Eventually.of_forall fun _ => eqv_in_proof_mv_polynomial_matrix _) @hrk hbelow o v hc
  simp only [hr', PreorderMatrixColTagData.pull, Sum.comp_elim] at hpure
  exact hpure

theorem elim_eq_exp_target {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : CardMonoCondition C R} {c₀ : C} {r₀ : R}
    {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.matrixGeneralLinearGroup.N (fun _ : ρ => ⟨c₀, 0⟩) (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.matrixGeneralLinearGroup.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v + Fintype.card ρ := by
  rw [r.tag_identity, r.tag_identity, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.existsCharZeroIsAlgClosed, neg_zero] using h

theorem c_identity_target {c : SubmoduleFinrankBoundConditionDualNumberFilterCondition I} {g : ℝ → ℝ}
    (h : c = extendCond I PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBoundAevalIff I x ∧ c = inrExtendCondDualNumberFilterCondition I x (g b)) : ∃ o, elimExtendCond I o = c := by
  rcases h with rfl | ⟨x, b, hx, hσ, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (inr_identity_dual_number_filter_condition hx hσ _).symm⟩

structure IndepCondition (F F' : Flat) (r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  mirror : ExpMulCondition F F'
  evalDistinctAdjoinIdentity : F.IsPositivelyHomogeneous
  mirrorAdjoinIdentity : F'.IsPositivelyHomogeneous
  mirrorInProof : TagMatrixConditionUltrafilterRec F r₀
  elim_inr_option_equiv_left_eq_aeval : MatrixMoveTagData r₀

variable {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (S : IndepCondition F F' r₀) (h : DualNumberFilterCondition F F' I r)
include S h

theorem IndepCondition.src_strict_bound (x : PartitionPath BinaryIndex) (b : ℝ) (hx : TagCondition I x) (hσ : 0 < valuationBoundAevalIff I x) :
    BelowKillAckMembershipKillData r (extendCond I PartitionPath.zero) (fun y => extendCond I (aevalIffEvalIff x y)) (valuationBoundAevalIff I x) b (inrExtendCondDualNumberFilterCondition I x (-b)) :=
  below_kill hσ (DualNumberFilterCondition.target S.mirrorAdjoinIdentity (DualNumberFilterCondition.matrix_general_linear_group S.mirror @h) hx hσ
    (chain_gt_pow_identity S.mirror S.mirrorInProof S.elim_inr_option_equiv_left_eq_aeval hx) (-b))

theorem IndepCondition.target (x : PartitionPath BinaryIndex) (b : ℝ) (hx : TagCondition I x) (hσ : 0 < valuationBoundAevalIff I x) :
    BelowKillAckMembershipKillDataTaggedFunctionalRealization r (extendCond I PartitionPath.zero) (fun y => extendCond I (aevalIffEvalIff x y)) (valuationBoundAevalIff I x) b (inrExtendCondDualNumberFilterCondition I x b) :=
  DualNumberFilterCondition.target S.evalDistinctAdjoinIdentity @h hx hσ (chain_gt_pow_identity_sub_bound S.mirrorInProof S.elim_inr_option_equiv_left_eq_aeval hx) b

omit S h in
def IndepCondition.valuationEqAlgebraMap (S : IndepCondition F F' r₀) (h : DualNumberFilterCondition F F' I r) (hs : r.LocSubmoduleConditionScalarSubmoduleMaps) : InjectiveIdentityMatrixAgreeTagData r₀ I where
  C := SubmoduleFinrankBoundConditionDualNumberFilterCondition I
  R := SubmoduleFinrankBoundConditionDualNumberFilterCondition I
  r := r
  pc := extendCond I
  pr := extendCond I
  injectiveIdentity x b := inrExtendCondDualNumberFilterCondition I x (-b)
  sτ := inrExtendCondDualNumberFilterCondition I
  matrixTagMatrixIccData := hs
  agree := DualNumberFilterCondition.tag_identity_adjoin_identity @h S.mirrorInProof
  source := S.src_strict_bound @h
  target := S.target @h
  extend_cond_eq_exp a v _ hc ha := DualNumberFilterCondition.extend_cond_eq_exp S.mirror S.evalDistinctAdjoinIdentity S.mirrorAdjoinIdentity @h a v hc fun i => c_identity_target (ha i)
  aeval_iff_eval_distinct_condition b v _ hc hb := elim_eq_exp_target (DualNumberFilterCondition.extend_cond_eq_exp S.mirror.symm S.mirrorAdjoinIdentity S.evalDistinctAdjoinIdentity (DualNumberFilterCondition.matrix_general_linear_group S.mirror @h)
    b v.transpose hc fun k => c_identity_target (g := id) (hb k))

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
