-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.RepresentsColumnFunctional
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.BoxValuationBoundEq
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.CardIdentity
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ExpIdentity
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.YLeValuationBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0


universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem RadialMetricAction.w_identity_tendsto_fst_normal {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) : w = x ⊞₂ y := by
  have mulMemOfReal : (1 / 2 : ℝ) * dist ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) = dist x y := by
    rw [RadialMetricAction.dist_identity, NNReal.coe_ofNat]
    ring
  rw [box, mid, RadialMetricAction.isometry_smul_closure_eq _ _ _ (by norm_num)]
  exact p_identity (by norm_num) (by rw [mulMemOfReal, dist_comm, h₁]) (by rw [h₂, ← mulMemOfReal]; norm_num)
theorem HasGaussianChainLaw.algebra_map_map_ring_hom {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} (hm : M.mass = 1) {Q : PartitionPath N → Prop}
    (hQ : PlusAevalIffScaleMoveAddData Q) {F : PartitionPath N → M.F} (h : HasGaussianChainLaw Q F) :
    F PartitionPath.zero = 0 ∧ (∀ x, Q x → (F x).firstMoment = 0 ∧ radius (F x) = x.norm ∧
      (∀ b, FiniteMassSubmoduleSystem.rank ((F x).step b) = gaussianRealReal x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.dilate ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → PartitionPath.OnCommonChain I x x' →
      conePairing (F x) (F x') = PartitionPath.entropyProfilePairing I x x' ∧ dist (F x) (F x') = PartitionPath.entropyProfileDist I x x' ∧
      ∀ ϑ, integratedColumnRank F (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ := by
  refine ⟨SkelGaussSumVertexParData.value_eq_zero_gaussian_geometry h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨SkelGaussSumVertexParData.low_identity h hx hx' hc, SkelGaussSumVertexParData.dist_identity_filtration_step_cardinality h hx hx' hc, SkelGaussSumVertexParData.valuation_bound_identity_box_valuation_bound_eq h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨SkelGaussSumVertexParData.add_eq_range h hx hI, SkelGaussSumVertexParData.add_monoid_algebra_eq_support h hx hI, SkelGaussSumVertexParData.step_eq_norm h hx hI, fun _ => SkelGaussSumVertexParData.eval_iff_eq_scale_roots h hQ hx⟩
private theorem lift_in_proof_tendsto_fst_normal {I : Finset N} {x : PartitionPath N} (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {ϱ : ℝ} (hLamBoundBound : 0 ≤ ϱ) :
    (x.lift ϱ I).IsNonnegativeFiltration :=
  ⟨⟨I, h.lift hLamBoundBound⟩, fun t ht => by
    rw [PartitionPath.lift, ite_eq_left ht, PartitionPath.restrict, hx.2 _ (by linarith), bot_sup_eq, RenamingLeBotIffTheory.valuation_bound_eq_bot]⟩
theorem GaussianSeedModel.lift_eq_valuation_bound (m : GaussianSeedModel N) {I : Finset N} {x : PartitionPath N} (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (PartitionPath.F (coordinatePartition I))) ⊞₂ m.F x := by
  have below := (h.lift_valuation_bound ϱ.2 le_rfl).1
  have top := (h.lift_valuation_bound le_rfl le_rfl).2.1
  rw [h.valuation_eq_zero] at below top
  exact SkelGaussSumVertexParData.box_valuation_bound_eq m.normal (lift_in_proof_tendsto_fst_normal hx h ϱ.2) hx (PartitionPath.ite_eq_left_eval_iff (I := I) le_rfl) below
    (h.lift_valuation_bound ϱ.2 le_rfl).2.1 top fun u hu => PartitionPath.valuation_bound_identity_partition_path_norm h hu ϱ.2
theorem GaussianSeedModel.rep (m : GaussianSeedModel N) : RepresentsColumnFunctional PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) m.M m.F :=
  ⟨m.mass, (HasGaussianChainLaw.algebra_map_map_ring_hom m.mass le_top_imp_map m.normal).1, fun _ _ => rfl⟩
private theorem GaussianSeedModel.move_identity_tendsto_fst_normal (m : GaussianSeedModel N) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ)
    (g : Equiv.Perm (SampleSpace N)) (hs : ∀ i, (s.x i).IsNonnegativeFiltration) (hg : IsRenaming g) :
    integratedColumnRank m.F (s.mapLabels (PartitionPath.move g)) = integratedColumnRank m.F s := by
  rw [dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b - s.β i) g hs hg)
private theorem GaussianSeedModel.box_card_identity_gt (m : GaussianSeedModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : FilteredColumnSystem N ρ κ) (I I' : Finset N) (x' : PartitionPath N) (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (on : s.IsSupportedOn I) (hx' : x'.IsNonnegativeFiltration)
    (hcovInProof : x'.IsFiltrationOn I') (hd : Disjoint I I') : integratedColumnRank m.F (s.mapLabels fun x => x.add x') = integratedColumnRank m.F s := by
  have box := SkelGaussSumVertexParData.card_identity_step_rank_integrals m.mass hs.2 (m.prod.p_eq_zero hd) (SubmoduleSystem.submodule_system_gt _) (SubmoduleSystem.submodule_system_gt _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', hcovInProof, rfl⟩) s.β
  rw [SkelGaussSumVertexParData.add_eq_range m.normal hx' hcovInProof, mul_zero, add_zero] at box
  rw [dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt, ← box]
  simp only [FilteredColumnSystem.mapLabels, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) hcovInProof hd]
private theorem GaussianSeedModel.b_gt (m : GaussianSeedModel N) : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) where
  add := add_identity_integral_congr_ae_of_forall_eq m.mass _ _
  diag x β hx := by
    rw [dite_eq_left_of_fintype_gt]
    refine (matrix_eq_sum_integral_congr_ae_of_forall_eq m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (FilteredColumnSystem.identitySystem x β).x j = x j from rfl, SkelGaussSumVertexParData.add_eq_range m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := card_matrix_le m.mass _ _
  triangular := add_identity_integral_add_le m.mass _ _
  move s g hs := m.move_identity_tendsto_fst_normal s g hs.1
  context := m.box_card_identity_gt
  raise := add_eq_card_integral_congr_ae_of_forall_eq m.mass _ _
theorem GaussianSeedModel.uniform_mordell_count_sharp_iff_root (m : GaussianSeedModel N) : GaussianFunctionalAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) m.Δ where
  columnFunctionalAxioms := m.b_gt
  primeDefectAxioms := m.primeDefectAxioms
  unit s i q hq _ _ := integral_congr_ae_of_forall_eq_step_rank_integrals m.mass _ s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul : ∀ i, m.F ((s.x i).dilate ξ) = ξ • m.F (s.x i) := fun i =>
      SkelGaussSumVertexParData.eval_iff_eq_scale_roots m.normal le_top_imp_map (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt, ← mul_identity_integral_congr_ae_of_forall_eq m.mass hs.2]
    simp only [FilteredColumnSystem.evalIff, smul]
  convex s hs := (convex_on_univ m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (dite_eq_left_of_fintype_gt m.F (s.withShifts β)).symm
  pair _ _ _ ϑ hx hx' hc := SkelGaussSumVertexParData.valuation_bound_identity_box_valuation_bound_eq m.normal m.mass hx hx' hc ϑ

theorem sum_bound_step_rank_integrals {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (hJImpl : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ IsRowAllocation v sh w ∧
      d i ≤ logWeightPlusEntropy v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsRowAllocation v sh w ∧ d' ≤ logWeightPlusEntropy v w := by
  refine SkelGaussSumVertexParData.sum_bound_exp_identity (l := l ×ˢ 𝓝[>] (0 : ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (hJImpl β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
theorem matrix_le_lam {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, IsRowAllocation v sh w → logWeightPlusEntropy v w ≤ C :=
  let ⟨C, hC⟩ := SkelGaussSumVertexParData.is_compact_exp_identity.bddAbove_image (SkelGaussSumVertexParData.continuous_in_proof_exp_identity v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, SkelGaussSumVertexParData.sub_iff_exp_identity h, rfl⟩⟩
theorem log_bound_tendsto_fst_normal {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : IsRowAllocation (fun _ _ => 1) sh w) :
    logWeightPlusEntropy (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have row : w () false = 1 - w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [logWeightPlusEntropy, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
theorem ColumnFunctionalAxioms.sum_bound_tendsto_fst_normal {Q : PartitionPath N → Prop} {f : ColumnFunctional N} (h : ColumnFunctionalAxioms Q f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (c : ρ → κ) (hs : s.IsAdmissible Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [FilteredColumnSystem.identitySystem, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩

end ArithmeticProofFramework
