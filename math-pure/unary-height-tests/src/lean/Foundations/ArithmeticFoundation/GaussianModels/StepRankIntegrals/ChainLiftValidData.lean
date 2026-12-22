-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ValidValid

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
open PartitionPath RadialMetricAction

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] (m : GaussianSeedModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : FilteredColumnSystem N ρ κ}

theorem mean_rep_le (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (on : s.IsSupportedOn I) (η : ℝ≥0) :
    integratedColumnRank m.F (up η I s) ≤ integratedColumnRank m.F s := by
  have mean := (m.rep.add_eq_range le_top_imp_map m.uniform_mordell_count_sharp_iff_root (ite_eq_left_eval_iff (I := I) le_rfl)).1
  have sFiniteInProof := antitone_ge m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [RadialMetricAction.value_eq_zero_radial_metric_action, x_identity, ← fun i => m.lift_eq_valuation_bound (hs.1 i) (on i)] at sFiniteInProof
  rwa [dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt]

structure ChainLiftValidData (realChainLiftValidData : ℝ) (I : Finset N) {κ : Type} (x : κ → PartitionPath N) : Prop where
  nonneg : 0 ≤ realChainLiftValidData
  on : ∀ i, (x i).IsFiltrationOn I
  chain : ∀ ϱ, realChainLiftValidData ≤ ϱ → ∀ i, ((x i).lift ϱ I).IsNonnegativeFiltration

theorem exists_eventually_at_top_eventually_ge_at {κ : Type} [Finite κ] {x : κ → PartitionPath N} (on : ∀ i, (x i).IsFiltrationOn I) : ∃ realChainLiftValidData, ChainLiftValidData realChainLiftValidData I x :=
  let ⟨realChainLiftValidData, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).at_top_lift))
  ⟨realChainLiftValidData, (h realChainLiftValidData le_rfl).1, on, fun ϱ hLamBoundBound => (h ϱ hLamBoundBound).2⟩

theorem antitone_on_gt_ici {realChainLiftValidData : ℝ} (h : ChainLiftValidData realChainLiftValidData I s.x) (hvImpl : GaussianRealCondition s.v) :
    AntitoneOn (fun ϱ => integratedColumnRank m.F (up ϱ I s)) (Set.Ici realChainLiftValidData) := fun ϱ hLamBoundBound σ _ le => by
  have sFiniteInProof := mean_rep_le m (s := up ϱ I s) ⟨h.chain ϱ hLamBoundBound, hvImpl⟩ (fun i => (h.on i).lift (h.nonneg.trans hLamBoundBound))
    (σ - ϱ).toNNReal
  simpa only [FilteredColumnSystem.mapLabels, fun i => (h.on i).lift_identity_block_copies, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using sFiniteInProof

variable {m} {f : ColumnFunctional N}

theorem exists_aeval_aeval_roots (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) {realChainLiftValidData : ℝ} (h : ChainLiftValidData realChainLiftValidData I s.x) (hvImpl : GaussianRealCondition s.v) :
    ∃ a b, ∀ ϱ, realChainLiftValidData ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id hvImpl
  refine ⟨∑ j, s.β (c j), integratedColumnRank m.F (up realChainLiftValidData I s), fun ϱ hLamBoundBound => ?_⟩
  have valid : (up ϱ I s).IsAdmissible PartitionPath.IsNonnegativeFiltration := ⟨h.chain ϱ hLamBoundBound, hvImpl⟩
  exact ⟨hf.b_gt.sum_bound_tendsto_fst_normal _ c valid hc,
    (hf.le _ valid).trans (antitone_on_gt_ici m h hvImpl Set.self_mem_Ici hLamBoundBound hLamBoundBound)⟩

theorem at_top_in_proof_chain_lift_valid_data (m : GaussianSeedModel N) : FilterTendstoIsAdmissibleValidData atTop (integratedColumnRank m.F) (limUnderEpsilon atTop (integratedColumnRank m.F)) := by
  refine tendsto_epsilon_spec le_rfl m.uniform_mordell_count_sharp_iff_root.columnFunctionalAxioms fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨realChainLiftValidData, h⟩ := exists_eventually_at_top_eventually_ge_at on
  obtain ⟨a, b, normLeEval⟩ := exists_aeval_aeval_roots m.uniform_mordell_count_sharp_iff_root.comap_algebra_map h hs.2
  have anti : Antitone fun ϱ => integratedColumnRank m.F (up (max ϱ realChainLiftValidData) I s) := fun ϱ σ le =>
    antitone_on_gt_ici m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (normLeEval _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop realChainLiftValidData] with ϱ hLamBoundBound
    rw [max_eq_left hLamBoundBound]

theorem b_gt_eventually_ge_at_top (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    FilterTendstoIsAdmissibleValidData 𝒰 f (limUnderEpsilon 𝒰 f) := by
  refine tendsto_epsilon_spec h𝒰 hf.b_gt fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨realChainLiftValidData, h⟩ := exists_eventually_at_top_eventually_ge_at on
  obtain ⟨a, b, normLeEval⟩ := exists_aeval_aeval_roots hf h hs.2
  exact ⟨_, tendsto_tendsto_gt 𝒰 (h𝒰 ((eventually_ge_atTop realChainLiftValidData).mono fun ϱ hLamBoundBound =>
    abs_le_max_abs_abs (normLeEval ϱ hLamBoundBound).1 (normLeEval ϱ hLamBoundBound).2))⟩

namespace FilterTendstoIsAdmissibleValidData
variable {J J' : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N} (lim : FilterTendstoIsAdmissibleValidData atTop J J') (h : GaussianFunctionalAxioms PartitionPath.IsNonnegativeFiltration J Δ)
include lim h

theorem eval_iff {ξ : ℝ} (hξ : 0 < ξ) (hs : s.IsAdmissible IsFinitelySupportedFiltration) : J' (s.evalIff ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := exists_elim_inr_subring hs
  have signIdentity := (lim.tendsto (s := s.evalIff ξ) ⟨fun i => aeval_iff_imp_map.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).dilate_of_pos hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (signIdentity.congr' ((linear_independent_gt_field hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, FilteredColumnSystem.evalIff, FilteredColumnSystem.mapLabels, lift_eq_eval_iff hξ]

theorem convex_on_gt (hs : s.IsAdmissible IsFinitelySupportedFiltration) : ConvexOn ℝ Set.univ fun β => J' (s.withShifts β) := by
  obtain ⟨I, on⟩ := exists_elim_inr_subring hs
  have polynomialInProof := fun β => lim.tendsto (s := s.withShifts β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (polynomialInProof _) (((polynomialInProof β).const_smul a).add ((polynomialInProof β').const_smul b))
    ((linear_independent_gt_field hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem eval_eq_zero {x x' : PartitionPath N} (hc : OnCommonChain I x x') (ϑ : ℝ) :
    J' (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (entropyProfileDist I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (is_admissible_in_proof_det_gt_from_blocks ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (exists_elim_inr_subring_valid_valid hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.at_top_lift, hc.2.1.at_top_lift, eventually_ge_atTop 0] with ϱ ch ch' hLamBoundBound
  rw [lift_identity_valid_valid, h.pair I _ _ ϑ ch ch' (hc.lift hLamBoundBound).1, (hc.lift hLamBoundBound).2]
end FilterTendstoIsAdmissibleValidData

theorem at_top_gt_chain_lift_valid_data (m : GaussianSeedModel N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    GaussianFunctionalAxioms IsFinitelySupportedFiltration (limUnderEpsilon atTop (integratedColumnRank m.F)) fun ℓ => limUnderEpsilon 𝒰 (m.Δ ℓ) :=
  have lim := at_top_in_proof_chain_lift_valid_data m
  have hAtTopIdentity : FilterTendstoIsAdmissibleValidData 𝒰 (integratedColumnRank m.F) (limUnderEpsilon atTop (integratedColumnRank m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { columnFunctionalAxioms := lim.b_gt le_rfl m.uniform_mordell_count_sharp_iff_root.columnFunctionalAxioms
    primeDefectAxioms := hAtTopIdentity.let_i_in_proof h𝒰 m.primeDefectAxioms fun _ hℓ => b_gt_eventually_ge_at_top (m.uniform_mordell_count_sharp_iff_root.let_ib_gt hℓ) h𝒰
    unit := fun _ i q hq => lim.lim_hs_eq le_rfl fun s => m.uniform_mordell_count_sharp_iff_root.unit s i q hq
    scale := fun _ _ hξ hs => lim.eval_iff m.uniform_mordell_count_sharp_iff_root hξ hs
    convex := fun _ hs => lim.convex_on_gt m.uniform_mordell_count_sharp_iff_root hs
    pair := fun _ _ _ ϑ _ _ hc => lim.eval_eq_zero m.uniform_mordell_count_sharp_iff_root hc ϑ }

end ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
