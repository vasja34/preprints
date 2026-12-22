-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.TendstoFstNormal
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.YIdentity
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallGt
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.StepGt
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralLeReal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0


universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

namespace RepresentsColumnFunctional
variable {Q : PartitionPath N → Prop} {J : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N} {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath N → M.F}
  (r : RepresentsColumnFunctional Q J M F) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ)

omit [DecidableEq N] in
private theorem is_admissible_in_proof_det_gt_from_blocks {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem deg_gt {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v)
    {x : κ → PartitionPath N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : jd v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (dite_eq_left_of_fintype_gt F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, hvImpl⟩)

include r h in
private theorem value_eq_zero_matrix_identity {x : PartitionPath N} (hx : Q x) : (F x).firstMoment = 0 := by
  have deg := r.deg_gt (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.columnFunctionalAxioms.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [matrix_eq_sum_integral_congr_ae_of_forall_eq r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem with_lp_identity {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ L2Filtration.jointRankMeasure (F x) (F x') := by
  have snd := L2Filtration.integrable_gt_measure_matrix_identity (F x) (F x')
  have univSupSubEqApp : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (L2Filtration.jointRankMeasure (F x) (F x')) := snd.add (integrable_const ϑ)
  have integralIdentityCoeffIdentity : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (L2Filtration.jointRankMeasure (F x) (F x')) :=
    IntegrableConstIsFiniteMeasureTheory.integrable_gt_volume ((L2Filtration.integrable_gt_prod_identity (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂ L2Filtration.jointRankMeasure (F x) (F x') := by
    rw [← r.deg _ (is_admissible_in_proof_det_gt_from_blocks hx hx' ϑ), dite_eq_left_of_fintype_gt, ← max_identity_integral_congr_ae_of_forall_eq r.mass]
    simp only [FilteredColumnSystem.twoColumnTest, apply_ite F]
  simp only [deg, split]
  rw [integral_add univSupSubEqApp integralIdentityCoeffIdentity, integral_add snd (integrable_const ϑ), ← L2Filtration.measure_identity_model, r.value_eq_zero_matrix_identity h hx',
    integral_const, L2Filtration.measure_identity_mem_lp_gt_measure, FiniteMassSubmoduleSystem.matrix_eq_range, r.mass, one_smul, zero_add]

private theorem gaussian_real_identity_sub_eq_app {x : PartitionPath N} (hx : Q x) :
    (F x).rankMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine SubmoduleZModConditionYIdentity.gaussian_real_identity_step_rank_integrals fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← SubmoduleZModConditionYIdentity.max_identity_y_identity, ← r.zero, ← r.with_lp_identity hQ h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.aeval_iff_partition_path_norm,
    hI.valuation_bound_eq_norm]

theorem step_eq_norm {x : PartitionPath N} (hx : Q x) (b : ℝ) : FiniteMassSubmoduleSystem.rank ((F x).step b) = gaussianRealReal x.norm b := by
  rw [← FiniteMassSubmoduleSystem.sub_card_eq, ← L2Filtration.rank_measure_ici_eq_val_step, r.gaussian_real_identity_sub_eq_app hQ h hx, SubmoduleZModConditionYIdentity.gaussian_real_identity_y_identity]
theorem value_eq_zero_sub_eq_app {x : PartitionPath N} (hx : Q x) (h0 : x ≠ PartitionPath.zero) (b : ℝ) : (F x).rankMeasure {b} = 0 := by
  rw [r.gaussian_real_identity_sub_eq_app hQ h hx, SubmoduleZModConditionYIdentity.gaussian_real_eq_zero (mt (hQ.plus hx).norm_eq_zero_iff.1 h0)]

private theorem point_submodule_eq_sqrt {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (hValuePosLimConstAddLe : 0 ≤ ϑ) :
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ = L2Filtration.integratedRelativeRank (F x) (F x') ϑ := by
  rw [r.with_lp_identity hQ h hx hx', L2Filtration.max_identity_det_gt_from_blocks _ _ _ hValuePosLimConstAddLe, add_sub_cancel_left]

theorem integrable_on_eq_ioi {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => L2Filtration.integratedRelativeRank (F x) (F x') ϑ + L2Filtration.integratedRelativeRank (F x') (F x) ϑ)
      (fun ϑ => (J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ hValuePosLimConstAddLe => by
    simp only [r.point_submodule_eq_sqrt hQ h hx hx' (le_of_lt hValuePosLimConstAddLe), r.point_submodule_eq_sqrt hQ h hx' hx (le_of_lt hValuePosLimConstAddLe)]
  refine ⟨((L2Filtration.integrable_on_ioi _ _).add (L2Filtration.integrable_on_ioi _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ L2Filtration.integratedRelativeRank y y' ϑ := fun _ _ _ => integral_nonneg fun _ => RealValuedLattice.rel_nonneg _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, L2Filtration.dist_eq_ioi,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem sub_le_norm {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') : J (FilteredColumnSystem.twoColumnTest x x' 0) ≤ dist (F x) (F x') := by
  have e := r.point_submodule_eq_sqrt hQ h hx hx' le_rfl
  simp only [sub_zero, L2Filtration.integratedRelativeRank] at e
  exact e.trans_le (L2Filtration.rel_le_dist_step_gt (L := M.Sub Unit) r.mass _ _)
theorem dist_eq_valuation_bound {I : Finset N} {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    dist (F x) (F x') = PartitionPath.entropyProfileDist I x x' := by
  have comm : PartitionPath.entropyProfileDist I x' x = PartitionPath.entropyProfileDist I x x' := by
    simp only [PartitionPath.entropyProfileDist, sub_sq_comm (x.entropyQuantile I _)]
  have sq := (r.integrable_on_eq_ioi hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    SubmoduleZModConditionYIdentity.ioi_eq_pow_y_identity] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem add_eq_range {x : PartitionPath N} (hx : Q x) : (F x).firstMoment = 0 ∧ radius (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.value_eq_zero_matrix_identity h hx, by rw [radius, ← r.zero, r.dist_eq_valuation_bound hQ h hx hQ.zero hI.aeval_iff_partition_path_norm, hI.valuation_bound_eq_norm]⟩
theorem eval_iff_eq_scale_roots {x : PartitionPath N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.dilate ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.eval_iff_partition_path_norm pos one_pos
  have matrixTaggedFunctionalRealization := hI.valuation_bound_eq_norm_partition_path_norm pos one_pos
  rw [PartitionPath.eval_iff_eq_x] at chain matrixTaggedFunctionalRealization
  refine SubmoduleZModConditionYIdentity.y_identity_step_rank_integrals ?_ ?_
  · rw [(r.add_eq_range hQ h (hQ.scale hx pos)).2, (r.add_eq_range hQ h hx).2, (hQ.plus hx).eval_iff_eq_norm pos]
  · rw [r.dist_eq_valuation_bound hQ h (hQ.scale hx pos) hx chain, matrixTaggedFunctionalRealization, (r.add_eq_range hQ h hx).2]
theorem tendsto_gt_is_homogeneous_subalgebra_condition {I : Type*} (l : Filter I) (Q' : PartitionPath N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' PartitionPath.zero)
    (M' : I → FiniteMassSubmoduleSystem.{0} ℚ) (hM' : ∀ i, (M' i).mass = 1) (F' : ∀ i, PartitionPath N → (M' i).F)
    (h0 : ∀ i, F' i PartitionPath.zero = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ), s.IsAdmissible Q' →
      Tendsto (fun i => integratedColumnRank (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : SubmoduleEval ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M' i) (w.eval (subRepresentsColumnFunctional Q' (F' i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := M) (w.eval (subRepresentsColumnFunctional Q' F)))) := by
  refine SubmoduleEval.tendsto_gt_general_position l M' _ M _ (fun v a => ?_) w
  refine SubmoduleZModConditionYIdentity.tendsto_gt_integral_congr_ae_of_forall_gt l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = PartitionPath.zero) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.value_eq_zero_sub_eq_app hQ h (le _ x.2) hx) (fun v c β hvImpl => ?_) v a
  rw [r.deg_gt hvImpl fun k => le _ (c k).2]
  simpa only [dite_eq_left_of_fintype_gt] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, hvImpl⟩

private theorem submodule_system_sub_step_rank_integrals {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : infinitePlaceInProof} (z : x a₀ = PartitionPath.zero) (z' : ∀ a, x a = PartitionPath.zero → x' a = PartitionPath.zero)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (β : κ → ℝ),
      GaussianRealCondition v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (infinitePlaceInProof × ℝ)) :
    FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (a i).elim ⊤ (subGaussianRealSub fun c => F (x' c))) =
      FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (a i).elim ⊤ (subGaussianRealSub fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (SubmoduleZModConditionYIdentity.tendsto_gt_integral_congr_ae_of_forall_gt (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = PartitionPath.zero) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.value_eq_zero_sub_eq_app hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.deg_gt hw fun k => hx (c k), r.deg_gt hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem submodule_system_sub_sub_eq_app {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zero ∧ x' a = PartitionPath.zero) (z' : ∀ a, x a = PartitionPath.zero ↔ x' a = PartitionPath.zero)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (β : κ → ℝ),
      GaussianRealCondition v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → infinitePlaceInProof) (b : κ → ℝ) :
    FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (F (x' (a i))).step (b i)) =
      FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (F (x (a i))).step (b i)) :=
  r.submodule_system_sub_step_rank_integrals hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem app_identity_finite_mass_systems : ∃ (M' : FiniteMassSubmoduleSystem.{0} ℚ) (F' : PartitionPath N → M'.F), RepresentsColumnFunctional Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.genClosure (subStepRankIntegrals Q F') ι = Set.univ := by
  have comapBound := FiniteMassSubmoduleSystem.gen_in_proof_gen_closure (M := M) (𝒰 := subStepRankIntegrals Q F)
  have lift : ∀ x, ∃ y, Q x → FiniteMassSubmoduleSystem.mapFiltration (M.genGenClosure (subStepRankIntegrals Q F)) (comapBound Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := FiniteMassSubmoduleSystem.range_eq_step.ge fun a =>
        FiniteMassSubmoduleSystem.a_membership_gen_closure (𝒰 := subStepRankIntegrals Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.genGenClosure (subStepRankIntegrals Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, FiniteMassSubmoduleSystem.cone_eq_app]
  refine ⟨M.gen (subStepRankIntegrals Q F), F', ⟨r.mass, (FiniteMassSubmoduleSystem.isometry_cone _ (comapBound Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, FiniteMassSubmoduleSystem.cone_eq_zero]
  · rw [← r.deg s hs, dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt, ← SubmoduleZModConditionYIdentity.integral_congr_ae_of_forall_gt comapBound]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← FiniteMassSubmoduleSystem.gen_eq_univ_gen_closure]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, comapBound.injective_algebra_map (e.trans (step x a hx).symm)⟩⟩
theorem sub_eq_app (gen : ∀ (ι : Type) [Fintype ι], M.genClosure (subStepRankIntegrals Q F) ι = Set.univ) :
    ∃ a : SubmoduleSystem.Action (renamingGroup N) M.toSubmoduleSystem,
      (∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((a.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S) ∧
      ∀ (g : renamingGroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (renamingGroup N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (subRepresentsColumnFunctional Q F) = subStepRankIntegrals Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.sub_eq_app (G := renamingGroup N) (subRepresentsColumnFunctional Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← FiniteMassSubmoduleSystem.submodule_system_identity_general_position, ← FiniteMassSubmoduleSystem.submodule_system_identity_general_position]
    exact (r.submodule_system_sub_step_rank_integrals hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, PartitionPath.aeval_iff_identity_value_nonneg])
      (fun v c β hvImpl => h.columnFunctionalAxioms.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, hvImpl⟩ g.2) t c).symm
  exact ⟨a.toAction, a.logLeNatAbs, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end RepresentsColumnFunctional

end ArithmeticProofFramework
