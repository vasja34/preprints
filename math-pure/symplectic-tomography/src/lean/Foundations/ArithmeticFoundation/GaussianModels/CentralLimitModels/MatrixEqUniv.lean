-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import ArithmeticFoundation.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem is_probability_measure_in_proof_matrix_eq_univ (hm : totalRank L = 1) (x y : L2Filtration L) : IsProbabilityMeasure (jointRankMeasure x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [measure_identity_mem_lp_gt_measure, hm])

theorem pos_nn_real_gt {t : ℝ≥0} (ht : t ≠ 0) (x y : L2Filtration L) :
    jointRankMeasure (t • x) (t • y) = (jointRankMeasure x y).map fun z => (t : ℝ) • z :=
  measure_identity _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step_bound_in_proof ht, step_bound_in_proof ht,
      ← joint_rank_measure_ici_prod_ici]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem measure_identity_matrix_eq_univ (hm : totalRank L = 1) : jointRankMeasure (0 : L2Filtration L) 0 = Measure.dirac 0 :=
  measure_identity _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), step_eq_bot, step_eq_bot]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, CompleteRankLattice.val_bot, Prod.le_def, ← hm, totalRank]
end L2Filtration

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}

instance (x x' : PartitionPath MixedAlphabetIndex) : IsProbabilityMeasure (L2Filtration.jointRankMeasure (P.F x) (P.F x')) :=
  L2Filtration.is_probability_measure_in_proof_matrix_eq_univ (L := P.M.Sub Unit) P.rep.mass _ _

theorem move_identity_matrix_eq_univ (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (g : renamingGroup MixedAlphabetIndex) :
    L2Filtration.jointRankMeasure (P.F (x.move g.1)) (P.F (x'.move g.1)) = L2Filtration.jointRankMeasure (P.F x) (P.F x') := by
  obtain ⟨act, logLeNatAbs, step⟩ := P.rep.sub_eq_app aeval_iff_imp_map P.model P.gen
  refine L2Filtration.measure_identity _ _ fun a b => ?_
  rw [L2Filtration.joint_rank_measure_ici_prod_ici, ← step g x a hx, ← step g x' b hx']
  exact (logLeNatAbs g Unit _).symm.trans (congrArg FiniteMassSubmoduleSystem.rank ((act.hom g).app_identity _ _))

theorem eval_iff_identity_matrix_eq_univ (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    L2Filtration.jointRankMeasure (P.F ((x.mv_polynomial_iff_aeval_arithmetic_action c).dilate w)) (P.F ((x'.mv_polynomial_iff_aeval_arithmetic_action c).dilate w)) =
      (L2Filtration.jointRankMeasure (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := move_identity_partition_paths c I
  rw [P.rep.eval_iff_eq_scale_roots aeval_iff_imp_map P.model ⟨_, hx.mv_polynomial_iff_aeval_arithmetic_action c⟩ ne, P.rep.eval_iff_eq_scale_roots aeval_iff_imp_map P.model ⟨_, hx'.mv_polynomial_iff_aeval_arithmetic_action c⟩ ne,
    L2Filtration.pos_nn_real_gt ne, hg x hx, hg x' hx', P.move_identity_matrix_eq_univ ⟨I, hx⟩ ⟨I, hx'⟩]

theorem prod_identity_matrix_eq_univ {I' : Finset MixedAlphabetIndex} {y y' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) (hy : y.IsFiltrationOn I')
    (hy' : y'.IsFiltrationOn I') (hd : Disjoint I I') : L2Filtration.jointRankMeasure (P.F (x.add y)) (P.F (x'.add y')) =
      ((L2Filtration.jointRankMeasure (P.F x) (P.F x')).prod (L2Filtration.jointRankMeasure (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset MixedAlphabetIndex} {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn A → ∀ a,
      SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact FiniteMassSubmoduleSystem.Indep.prod_identity_gaussian_models (P.prod.p_eq_zero hd) (SubmoduleSystem.submodule_system_gt _) (SubmoduleSystem.submodule_system_gt _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem eval_iff_eq_measure (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    L2Filtration.jointRankMeasure (P.F (PartitionPath.mprInProof s fun k => (x.mv_polynomial_iff_aeval_arithmetic_action (c k)).dilate (w k)))
        (P.F (PartitionPath.mprInProof s fun k => (x'.mv_polynomial_iff_aeval_arithmetic_action (c k)).dilate (w k))) =
      (Measure.pi fun _ : J => L2Filtration.jointRankMeasure (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have disjointSpan : ∀ {k k'}, k ≠ k' → Disjoint (I.image (MixedAlphabetIndex.supIdentity (c k))) (I.image (MixedAlphabetIndex.supIdentity (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (MixedAlphabetIndex.sup_identity_iff e).1).symm
  have on : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn I → ∀ s : Finset J, (PartitionPath.mprInProof s fun k => (z.mv_polynomial_iff_aeval_arithmetic_action (c k)).dilate (w k)).IsFiltrationOn
      (s.biUnion fun k => I.image (MixedAlphabetIndex.supIdentity (c k))) := fun hz s =>
    PartitionPath.bi_union_in_proof s _ _ (fun k _ => (hz.mv_polynomial_iff_aeval_arithmetic_action _).dilate_of_pos (hw k)) fun _ _ _ _ ne => disjointSpan ne
  induction s using Finset.induction_on with
  | empty =>
    rw [PartitionPath.empty_eq_aeval_iff, PartitionPath.empty_eq_aeval_iff, P.rep.zero,
      L2Filtration.measure_identity_matrix_eq_univ (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [PartitionPath.insert_identity, PartitionPath.insert_identity, measure_eq_prod _ w hk, ← ih, ← P.eval_iff_identity_matrix_eq_univ hx hx' (c k) (hw k)]
    exact P.prod_identity_matrix_eq_univ ((hx.mv_polynomial_iff_aeval_arithmetic_action _).dilate_of_pos (hw k)) ((hx'.mv_polynomial_iff_aeval_arithmetic_action _).dilate_of_pos (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjointSpan fun e => hk (e ▸ hk'))
end RepresentedGaussianModel

theorem PosMoveAddData.matrix_eq_univ_central_limit_models (W : PosMoveAddData) (x : PartitionPath MixedAlphabetIndex) :
    W.matrixBlockCopies x = PartitionPath.mprInProof Finset.univ fun c : W.s => (x.mv_polynomial_iff_aeval_arithmetic_action c).dilate (W.w c) := by
  funext t
  simp only [PosMoveAddData.matrixBlockCopies, PartitionPath.mprInProof, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.mv_polynomial_iff_aeval_arithmetic_action c).dilate (W.w c) t,
    Finset.inf_attach W.s fun c => (x.mv_polynomial_iff_aeval_arithmetic_action c).dilate (W.w c) t]

end ArithmeticProofFramework
