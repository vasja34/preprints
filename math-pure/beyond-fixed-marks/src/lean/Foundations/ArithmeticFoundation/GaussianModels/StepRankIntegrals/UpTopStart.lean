-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ChainLiftValidData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0


universe u

namespace GaussianSeedModel
variable (m : GaussianSeedModel MixedAlphabetIndex)
theorem exists_at_top_tendsto : ∃ (J : ColumnFunctional MixedAlphabetIndex) (Δ : ℕ → ColumnFunctional MixedAlphabetIndex), m.IsAdmissibleSubringCondition J ∧ GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ :=
  ⟨_, _, fun _ _ => (LeOfTendstoOfTendstoCongrTheory.at_top_in_proof_chain_lift_valid_data m).tendsto, LeOfTendstoOfTendstoCongrTheory.at_top_gt_chain_lift_valid_data m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def integralIdentityCoeffIdentity (f : ColumnFunctional MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (ϑ : ℝ) : ℝ :=
  (f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (f (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)

private theorem dist_identity_det_gt_from_blocks {I I' : Finset MixedAlphabetIndex} {x y x' y' : PartitionPath MixedAlphabetIndex} (ofRealIdentity : x.IsNonnegativeFiltration) (subIffAsIdeal : y.IsNonnegativeFiltration)
    (upTop : x'.IsNonnegativeFiltration) (upTopUpTopStart : y'.IsNonnegativeFiltration) (hx : x.IsFiltrationOn I) (hy : y.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I') (hy' : y'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : PartitionPath MixedAlphabetIndex} (hz : z.IsNonnegativeFiltration) => (m.rep.add_eq_range le_top_imp_map m.uniform_mordell_count_sharp_iff_root hz).1
  rw [m.add I I' x x' ofRealIdentity upTop hx hx' hd, m.add I I' y y' subIffAsIdeal upTopUpTopStart hy hy' hd]
  exact FiniteMassSubmoduleSystem.Indep.dist_identity_sublattice_bot_top_ici_data (m.prod.p_eq_zero hd) (SubmoduleSystem.submodule_system_gt _) (SubmoduleSystem.submodule_system_gt _) m.mass
    (fun a => .gen ⟨x, a, ofRealIdentity, hx, rfl⟩) (fun a => .gen ⟨x', a, upTop, hx', rfl⟩) (fun a => .gen ⟨y, a, subIffAsIdeal, hy, rfl⟩)
    (fun a => .gen ⟨y', a, upTopUpTopStart, hy', rfl⟩) ((mean ofRealIdentity).trans (mean subIffAsIdeal).symm)

private theorem lift_mem_icc_up_top_start {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} {realChainLiftValidData ϱ : ℝ}
    (h : LeOfTendstoOfTendstoCongrTheory.ChainLiftValidData realChainLiftValidData I fun b : Bool => if b then x' else x) (hLamBoundBound : realChainLiftValidData ≤ ϱ) (ϑ : ℝ) :
    integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x.lift realChainLiftValidData I) (x'.lift realChainLiftValidData I) ϑ) - ϑ) := by
  have low := m.uniform_mordell_count_sharp_iff_root.columnFunctionalAxioms.sum_bound_tendsto_fst_normal _ (fun _ => true)
    (LeOfTendstoOfTendstoCongrTheory.is_admissible_in_proof_det_gt_from_blocks (h.chain ϱ hLamBoundBound false) (h.chain ϱ hLamBoundBound true) ϑ) fun _ _ => rfl
  have sFiniteInProof := LeOfTendstoOfTendstoCongrTheory.antitone_on_gt_ici m (s := FilteredColumnSystem.twoColumnTest x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici hLamBoundBound hLamBoundBound
  simp only [LeOfTendstoOfTendstoCongrTheory.lift_identity_valid_valid] at sFiniteInProof
  exact ⟨sub_nonneg.2 (by simpa [FilteredColumnSystem.twoColumnTest] using low), sub_le_sub_right sFiniteInProof ϑ⟩

variable {m} {J : ColumnFunctional MixedAlphabetIndex} {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (hJImpl : m.IsAdmissibleSubringCondition J) (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ)
  {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath MixedAlphabetIndex → M.F} (r : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F)

include hJImpl in
private theorem IsAdmissibleSubringCondition.tendsto_gt_lift {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (FilteredColumnSystem.twoColumnTest x x' ϑ))) := by
  simpa only [LeOfTendstoOfTendstoCongrTheory.lift_identity_valid_valid] using hJImpl _ I (LeOfTendstoOfTendstoCongrTheory.is_admissible_in_proof_det_gt_from_blocks ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (LeOfTendstoOfTendstoCongrTheory.exists_elim_inr_subring_valid_valid hx hx' ϑ)

include hJImpl h r
theorem IsAdmissibleSubringCondition.tendsto_gt_dist {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨realChainLiftValidData, start⟩ := LeOfTendstoOfTendstoCongrTheory.exists_eventually_at_top_eventually_ge_at (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : LeOfTendstoOfTendstoCongrTheory.ChainLiftValidData realChainLiftValidData I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ hLamBoundBound => by
      rintro (_ | _)
      exacts [start.chain ϱ hLamBoundBound true, start.chain ϱ hLamBoundBound false]⟩
  have formula := fun ϱ hLamBoundBound =>
    m.rep.integrable_on_eq_ioi le_top_imp_map m.uniform_mordell_count_sharp_iff_root (start.chain ϱ hLamBoundBound false) (start.chain ϱ hLamBoundBound true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, integralIdentityCoeffIdentity (integratedColumnRank m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, integralIdentityCoeffIdentity J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (integralIdentityCoeffIdentity (integratedColumnRank m.F) (x.lift realChainLiftValidData I) (x'.lift realChainLiftValidData I))
      ((eventually_ge_atTop realChainLiftValidData).mono fun ϱ hLamBoundBound => (formula ϱ hLamBoundBound).1.aestronglyMeasurable)
      ((eventually_ge_atTop realChainLiftValidData).mono fun ϱ hLamBoundBound => .of_forall fun ϑ => ?_) (formula realChainLiftValidData le_rfl).1
      (.of_forall fun ϑ => ((hJImpl.tendsto_gt_lift hx hx' ϑ).sub_const ϑ).add ((hJImpl.tendsto_gt_lift hx' hx ϑ).sub_const ϑ))
    have left := m.lift_mem_icc_up_top_start start hLamBoundBound ϑ
    have right := m.lift_mem_icc_up_top_start start' hLamBoundBound ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, integralIdentityCoeffIdentity J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.integrable_on_eq_ioi aeval_iff_imp_map h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop realChainLiftValidData).mono fun ϱ hLamBoundBound => ?_)
  exact (congrArg _ (formula ϱ hLamBoundBound).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem IsAdmissibleSubringCondition.distance_of_lift (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := hJImpl.tendsto_gt_dist h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.lift_identity_block_copies, hx'.lift_identity_block_copies] at lim
  exact tendsto_nhds_unique lim ((hJImpl.tendsto_gt_dist h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem IsAdmissibleSubringCondition.dist_identity_det_gt_from_blocks {I I' : Finset MixedAlphabetIndex} {x y x' y' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hy : y.IsFiltrationOn I)
    (hx' : x'.IsFiltrationOn I') (hy' : y'.IsFiltrationOn I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((hJImpl.tendsto_gt_dist h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((hJImpl.tendsto_gt_dist h r hx hy).pow 2).add ((hJImpl.tendsto_gt_dist h r hx' hy').pow 2))
  filter_upwards [hx.at_top_lift, hy.at_top_lift, hx'.at_top_lift,
    hy'.at_top_lift, eventually_ge_atTop 0] with ϱ ofRealIdentity subIffAsIdeal upTop upTopUpTopStart hLamBoundBound
  rw [PartitionPath.lift_identity_partition_paths hx hx' hd hLamBoundBound, PartitionPath.lift_identity_partition_paths hy hy' hd hLamBoundBound]
  exact m.dist_identity_det_gt_from_blocks ofRealIdentity subIffAsIdeal upTop upTopUpTopStart (hx.lift hLamBoundBound) (hy.lift hLamBoundBound) (hx'.lift hLamBoundBound) (hy'.lift hLamBoundBound) hd

private theorem IsAdmissibleSubringCondition.dist_identity_up_top_start {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := hJImpl.dist_identity_det_gt_from_blocks h r hx (hx.dilate_of_pos (ξ := (2 : ℝ≥0)) (by norm_num)) hx' PartitionPath.aeval_iff_elim_inr hd
  have matrixTaggedFunctionalRealization := hJImpl.dist_identity_det_gt_from_blocks h r hx PartitionPath.aeval_iff_elim_inr PartitionPath.aeval_iff_elim_inr hx' hd
  have mvPolynomialEqLam : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using RadialMetricAction.dist_smul_smul_eq_abs_sub 1 2 (F x)
  rw [PartitionPath.aeval_iff_eq_x, r.eval_iff_eq_scale_roots aeval_iff_imp_map h ⟨I, hx⟩ two_ne_zero, mvPolynomialEqLam, r.zero] at double
  rw [PartitionPath.aeval_iff_eq_x, PartitionPath.add_comm', PartitionPath.aeval_iff_eq_x, r.zero, dist_comm 0] at matrixTaggedFunctionalRealization
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans matrixTaggedFunctionalRealization.symm)

theorem IsAdmissibleSubringCondition.add (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  w_identity_tendsto_fst_normal (hJImpl.dist_identity_up_top_start h r hx hx' hd)
    (by rw [PartitionPath.add_comm', hJImpl.dist_identity_up_top_start h r hx' hx hd.symm, dist_comm])

omit hJImpl in
private theorem matrix_identity_up_top_start {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hc : PartitionPath.OnCommonChain I x x') :
    conePairing (F x) (F x') = PartitionPath.entropyProfilePairing I x x' := by
  rw [conePairing, (r.add_eq_range aeval_iff_imp_map h ⟨I, hc.1⟩).2, (r.add_eq_range aeval_iff_imp_map h ⟨I, hc.2.1⟩).2,
    r.dist_eq_valuation_bound aeval_iff_imp_map h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, PartitionPath.valuation_bound_identity_partition_path hc.1 hc.2.1, hc.1.norm_eq_valuation_bound, hc.2.1.norm_eq_valuation_bound]
  ring

theorem IsAdmissibleSubringCondition.lift (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x := by
  have top : (PartitionPath.F (coordinatePartition I)).IsFiltrationOn I := PartitionPath.zero_le_one_move le_rfl
  have up : (x.lift ϱ I).IsFiltrationOn I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn I → radius (F z) ^ 2 = PartitionPath.entropyProfilePairing I z z := fun hz => by
    rw [(r.add_eq_range aeval_iff_imp_map h ⟨I, hz⟩).2, hz.norm_eq_valuation_bound]
  have up_top := matrix_identity_up_top_start h r (hx.lift_valuation_bound ϱ.coe_nonneg le_rfl).2.1
  have hMatrixIdentityIdentityStepRankIntegrals := matrix_identity_up_top_start h r (hx.lift_valuation_bound ϱ.coe_nonneg le_rfl).1
  have hMatrixIdentityIdentityUpTopStart := matrix_identity_up_top_start h r (hx.lift_valuation_bound le_rfl le_rfl).2.1
  rw [hx.valuation_eq_zero] at hMatrixIdentityIdentityStepRankIntegrals hMatrixIdentityIdentityUpTopStart
  have expand := fun {z : PartitionPath MixedAlphabetIndex} (hz : z.IsFiltrationOn I) => PartitionPath.valuation_bound_identity_partition_path_norm hx hz ϱ.coe_nonneg
  have self : radius (F (x.lift ϱ I)) ^ 2 =
      conePairing (F (x.lift ϱ I)) (ϱ • F (PartitionPath.F (coordinatePartition I))) + conePairing (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, matrix_identity_cat0_geometry, up_top, hMatrixIdentityIdentityStepRankIntegrals, PartitionPath.valuation_bound_identity_ideal_ind_rename_bind_data I _ (x.lift ϱ I),
      PartitionPath.valuation_bound_identity_ideal_ind_rename_bind_data I x]
  have box : radius (ϱ • F (PartitionPath.F (coordinatePartition I)) ⊞₂ F x) ^ 2 = radius (F (x.lift ϱ I)) ^ 2 := by
    rw [self, pow_eq_matrix, valuation_identity_distance_under_scaling, mul_pow, sq top, sq hx, matrix_identity_ideal_ind_rename_bind_data, matrix_identity_cat0_geometry, matrix_identity _ (F x), hMatrixIdentityIdentityUpTopStart, up_top,
      hMatrixIdentityIdentityStepRankIntegrals, expand top, expand hx, PartitionPath.valuation_bound_identity_ideal_ind_rename_bind_data I x (PartitionPath.F _)]
    ring
  exact w_identity ((sq_eq_sq₀ (value_nonneg _) (value_nonneg _)).1 box).ge (box.trans self).le
end GaussianSeedModel

end ArithmeticProofFramework
