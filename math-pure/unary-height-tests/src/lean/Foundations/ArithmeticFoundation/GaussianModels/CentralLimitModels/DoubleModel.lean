-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import ArithmeticFoundation.GaussianModels.CentralLimitModels.LimValid
import ArithmeticFoundation.GaussianModels.CentralLimitModels.MatrixEqUniv
import ArithmeticFoundation.GaussianModels.CentralLimitModels.ExistsSubmoduleEval
import ArithmeticFoundation.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

private theorem dist_identity_double_model {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, RadialMetricAction.dist_identity, dist_comm, mid, dist_identity_priority_normed_add_comm_group x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) (W : ℕ → PosMoveAddData) (𝒰 : Ultrafilter ℕ)
theorem exists_matrix_model : ∃ J Δ, P.IsAdmissibleTendstoCondition W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => ultralimit 𝒰 fun i => P.Δ ℓ (s.mapLabels (W i).matrixBlockCopies), fun s hs =>
    ⟨(P.matrix_gt_lim_valid P.model.comap_algebra_map 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.matrix_gt_lim_valid (P.model.let_ib_gt hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem matrix_identity_double_model (W : PosMoveAddData) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    L2Filtration.jointRankMeasure (P.F (W.matrixBlockCopies x)) (P.F (W.matrixBlockCopies x')) = W.castGtNeSec (L2Filtration.jointRankMeasure (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.matrix_eq_univ_central_limit_models, W.matrix_eq_univ_central_limit_models, PosMoveAddData.castGtNeSec]
  exact P.eval_iff_eq_measure (I := I ∪ I') (hI.elim_condition_mono_finite Finset.subset_union_left) (hI'.elim_condition_mono_finite Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem action_eq_y_double_model (hW : PosMoveAddData.AtTopMeasureCondition W) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂ L2Filtration.jointRankMeasure (P.F ((W i).matrixBlockCopies x)) (P.F ((W i).matrixBlockCopies x'))) atTop
          (𝓝 (∫ z, f z ∂measureTaggedFunctionalRealization p q r)) := by
  have h2 : MemLp id 2 (L2Filtration.jointRankMeasure (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨L2Filtration.mem_lp_gt_measure _ _, L2Filtration.mem_lp_gt_measure_l2_filtrations _ _⟩
  have h0 : ∫ z, z ∂ L2Filtration.jointRankMeasure (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.add_eq_range aeval_iff_imp_map P.model hx).1]
    nth_rw 2 [(P.rep.add_eq_range aeval_iff_imp_map P.model hx).1]
    rw [← (P.rep.add_eq_range aeval_iff_imp_map P.model hx').1, L2Filtration.measure_identity_first_moment _ (P.F x'), L2Filtration.measure_identity_model (P.F x),
      ← integral_pair (L2Filtration.integrable_gt_prod_identity _ _) (L2Filtration.integrable_gt_measure_matrix_identity _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.tendsto_bound_cast_gt_ne_sec _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (L2Filtration.mem_lp_gt_measure (P.F x) (P.F x')).integrable_sq
    have sq₂ := (L2Filtration.mem_lp_gt_measure_l2_filtrations (P.F x) (P.F x')).integrable_sq
    have detEqUniv := (L2Filtration.integrable_gt_measure_bounded_step_filtrations (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub detEqUniv
    rw [L2Filtration.dist_sq_eq_integral_sq_sub]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ detEqUniv, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.matrix_identity_double_model _ hx hx', integral_eq_gaussian_real p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : ColumnFunctional MixedAlphabetIndex} {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (hl : P.IsAdmissibleTendstoCondition W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : PosMoveAddData.AtTopMeasureCondition W)
include hl h𝒰 hW

private theorem IsAdmissibleTendstoCondition.eval_eq_zero {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) :
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.action_eq_y_double_model hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have integralIdentityCoeffIdentity := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [max_identity_measure_eq_prod hd] at integralIdentityCoeffIdentity
  have valid : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) integralIdentityCoeffIdentity
  rw [(W i).matrix_identity_lim_valid]
  exact P.rep.with_lp_identity aeval_iff_imp_map P.model ((W i).matrix_in_proof_lim_valid hx) ((W i).matrix_in_proof_lim_valid hx') ϑ

theorem IsAdmissibleTendstoCondition.uniform_mordell_count_sharp_iff_root : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ :=
  have lim : FilterTendstoIsAdmissibleLimData 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { columnFunctionalAxioms := lim.b_gt P.model.columnFunctionalAxioms
    primeDefectAxioms := lim.let_i_in_proof P.model.primeDefectAxioms fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).matrix_is_admissible hs) ((W i).matrix_is_admissible hs')
    scale := fun s _ hξ hs => lim.eval_iff P.model s hξ hs
    convex := fun s hs => lim.convex_on_gt P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.dist_eq_valuation_bound aeval_iff_imp_map P.model hx hx' hc]
      exact hl.eval_eq_zero h𝒰 hW hx hx' ϑ }
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath MixedAlphabetIndex → M.F} (r : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F)
include r

private theorem IsAdmissibleTendstoCondition.tendsto_gt_is_homogeneous_subalgebra_condition {ι : Type} [Fintype ι] (w : SubmoduleEval ℚ ({x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} × ℝ) ι) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := P.M) (w.eval (subRepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration fun x => P.F ((W i).matrixBlockCopies x)))) 𝒰
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := M) (w.eval (subRepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration F)))) := by
  refine r.tendsto_gt_is_homogeneous_subalgebra_condition aeval_iff_imp_map (hl.uniform_mordell_count_sharp_iff_root h𝒰 hW) _ PartitionPath.IsFinitelySupportedFiltration (fun _ h => h) aeval_iff_imp_map.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).matrix_eq_zero_block_copies, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).matrix_is_admissible hs), dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt]
  rfl

private theorem IsAdmissibleTendstoCondition.dist_eq_pow_double_model {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ L2Filtration.jointRankMeasure (F x) (F x') = measureTaggedFunctionalRealization p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.action_eq_y_double_model hW hx hx'
  refine ⟨p, q, s, hd, le_antisymm_cont_eq (l := 𝒰)
    (fun i => L2Filtration.jointRankMeasure (P.F ((W i).matrixBlockCopies x)) (P.F ((W i).matrixBlockCopies x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [L2Filtration.joint_rank_measure_ici_prod_ici]
    have word := hl.tendsto_gt_is_homogeneous_subalgebra_condition h𝒰 hW r ((SubmoduleEval.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [SubmoduleEval.eval, subRepresentsColumnFunctional] at word
    exact word
  · have matrixEqFinitePlace : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf matrixEqFinitePlace).mono_left h𝒰

theorem IsAdmissibleTendstoCondition.dist_identity_filtration_step_cardinality {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.dist_eq_pow_double_model h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, L2Filtration.dist_sq_eq_integral_sq_sub, law, integral_eq_pow]
theorem IsAdmissibleTendstoCondition.sub_eq_submodule_system (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) : ∃ p q r, ∀ a b,
    FiniteMassSubmoduleSystem.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTail p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.dist_eq_pow_double_model h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← real_identity_measure_eq_prod, ← law, L2Filtration.joint_rank_measure_ici_prod_ici]; rfl⟩
theorem IsAdmissibleTendstoCondition.inl_mem_inr : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_submodule_eval hS
  obtain ⟨w', rfl, hcovInProof⟩ := exists_submodule_eval hT
  obtain ⟨v, hvImpl⟩ := w.sub_eq_eval w'
  have step : ∀ i {A : Finset MixedAlphabetIndex} (x : PartitionPath MixedAlphabetIndex) (a : ℝ), x.IsFinitelySupportedFiltration → x.IsFiltrationOn A →
      (P.F ((W i).matrixBlockCopies x)).step a ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration P.F ((W i).cardLeMul A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).matrix_in_proof_lim_valid hx, (W i).matrix_bi_union hA, rfl⟩
  have lim := hl.tendsto_gt_is_homogeneous_subalgebra_condition h𝒰 hW r v
  rw [hvImpl M.toSubmoduleSystem] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.tendsto_gt_is_homogeneous_subalgebra_condition h𝒰 hW r w).mul (hl.tendsto_gt_is_homogeneous_subalgebra_condition h𝒰 hW r w'))
  rw [hvImpl P.M.toSubmoduleSystem]
  exact P.prod _ _ ((W i).disjoint_in_proof_block_copies hd) _ _ (on _ _ _ (step i)) (hcovInProof _ _ _ (step i))

private theorem IsAdmissibleTendstoCondition.w_identity {y x x' : PartitionPath MixedAlphabetIndex} (hy : y.IsFinitelySupportedFiltration) (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFinitelySupportedFiltration → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.eval_iff_eq_scale_roots aeval_iff_imp_map (hl.uniform_mordell_count_sharp_iff_root h𝒰 hW) hz two_ne_zero,
        ← P.rep.eval_iff_eq_scale_roots aeval_iff_imp_map P.model hz two_ne_zero]
      exact hl.dist_identity_filtration_step_cardinality h𝒰 hW r hy (aeval_iff_imp_map.scale hz (by norm_num))
  refine w_identity_tendsto_fst_normal ?_ ?_
  · rw [double hx, h, dist_identity_double_model, hl.dist_identity_filtration_step_cardinality h𝒰 hW r hx hx']
  · rw [double hx', h, box_mid_identity_eq, dist_identity_double_model, hl.dist_identity_filtration_step_cardinality h𝒰 hW r hx hx', dist_comm]

theorem IsAdmissibleTendstoCondition.add (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.w_identity h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem IsAdmissibleTendstoCondition.lift (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.valuation_eq_zero, RadialMetricAction.value_eq_zero_radial_metric_action, x_identity]
  have top : (PartitionPath.F (coordinatePartition I)).IsFinitelySupportedFiltration := ⟨I, PartitionPath.zero_le_one_move le_rfl⟩
  rw [← r.eval_iff_eq_scale_roots aeval_iff_imp_map (hl.uniform_mordell_count_sharp_iff_root h𝒰 hW) top ne]
  refine hl.w_identity h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (aeval_iff_imp_map.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.eval_iff_eq_scale_roots aeval_iff_imp_map P.model top ne, P.lift ϱ I x hx]
theorem IsAdmissibleTendstoCondition.distance_of_lift (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.dist_identity_filtration_step_cardinality h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.dist_lift ϱ I x x' hx hx').trans (hl.dist_identity_filtration_step_cardinality h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end RepresentedGaussianModel

end ArithmeticProofFramework
