-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.PartitionStepFunctions.FoundationsLemmas
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ApproxDivLeDivRight
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SetoidComap

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace PartitionPath
variable {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (k : ℕ)

theorem pull_submodule_card (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) : (x.pull k).IsNonnegativeFiltration ∧ (x.pull k).IsFiltrationOn (MixedAlphabetIndex.submodule_card_power_estimates k I) :=
  ClassDefReducibilityWarnTheory.pull_submodule_card k h
theorem disjoint_submodule_card (h : Disjoint I I') (k' : ℕ) : Disjoint (MixedAlphabetIndex.submodule_card_power_estimates k I) (MixedAlphabetIndex.submodule_card_power_estimates k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := ClassDefReducibilityWarnTheory.submodule_card_iff.1 hb
  obtain ⟨n', hn', j', -, e⟩ := ClassDefReducibilityWarnTheory.submodule_card_iff.1 hb'
  exact Finset.disjoint_left.1 h hn ((ClassDefReducibilityWarnTheory.n_identity_approx_div_le_div_right e).1 ▸ hn')
theorem pull_identity_tendsto_gt_dist (x x' : PartitionPath MixedAlphabetIndex) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl

theorem submodule_card_pull (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : OnCommonChain I x x') :
    OnCommonChain (MixedAlphabetIndex.submodule_card_power_estimates k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := ClassDefReducibilityWarnTheory.pull_submodule_card k h.1
  obtain ⟨c', hcovInProof⟩ := ClassDefReducibilityWarnTheory.pull_submodule_card k h.2.1
  refine ⟨on, hcovInProof, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [ClassDefReducibilityWarnTheory.valuation_bound_identity_sum_mem_submodule c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [ClassDefReducibilityWarnTheory.valuation_bound_identity_sum_mem_submodule c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [ClassDefReducibilityWarnTheory.sup_eq_left_pos_eq h.1 hs, ClassDefReducibilityWarnTheory.sup_eq_left_pos_eq h.2.1 ht] at this
  rw [ClassDefReducibilityWarnTheory.sup_eq_left_pos_eq on hs, ClassDefReducibilityWarnTheory.sup_eq_left_pos_eq hcovInProof ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => ClassDefReducibilityWarnTheory.monotone_setoid _ le) fun le => ClassDefReducibilityWarnTheory.monotone_setoid _ le
theorem tendsto_gt_submodule_card (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : OnCommonChain I x x') :
    Tendsto (fun k => entropyProfilePairing (MixedAlphabetIndex.submodule_card_power_estimates k I) (x.pull k) (x'.pull k)) atTop (𝓝 (entropyProfilePairing I x x')) :=
  ClassDefReducibilityWarnTheory.tendsto_gt_submodule_card hx hx' h.1 h.2.1
end PartitionPath

theorem GaussianSeedModel.cauchy_seq_gt_pull (m : GaussianSeedModel BinaryIndex) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsNonnegativeFiltration) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := ClassDefReducibilityWarnTheory.dist_bound_setoid_comap m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, CoordinateAlphabet.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := ClassDefReducibilityWarnTheory.submodule_card_inclusion le (subset_refl I)
  rw [dist_comm]
  exact (close (MixedAlphabetIndex.submodule_card_power_estimates k' I) _ _ (ClassDefReducibilityWarnTheory.valuation_bound_le_setoid sub) (ClassDefReducibilityWarnTheory.valuation_bound_le_setoid subset_rfl)
    ((ClassDefReducibilityWarnTheory.size_bound_approx_div_le_div_right le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem GaussianSeedModel.tendsto_gt_dist_step_rank_integrals (m : GaussianSeedModel BinaryIndex) {I : Finset MixedAlphabetIndex} {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (SampleSpace BinaryIndex), (∀ k, IsRenaming (h k)) ∧
      ∀ x : PartitionPath MixedAlphabetIndex, x.IsNonnegativeFiltration → x.IsFiltrationOn I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, supportEqAlgebraMap, lim⟩ := ClassDefReducibilityWarnTheory.equiv_gt_size hg
  refine ⟨h, fun k => ⟨_, supportEqAlgebraMap k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := ClassDefReducibilityWarnTheory.dist_bound_setoid_comap m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := ClassDefReducibilityWarnTheory.valuation_bound_le_setoid (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ClassDefReducibilityWarnTheory.pull_eq_approx k x, ClassDefReducibilityWarnTheory.setoid_comap_identity]
  exact (close (MixedAlphabetIndex.submodule_card_power_estimates k I) (g.symm ∘ MixedAlphabetIndex.approx k) _ (fun _ _ e => hg.fderiv_identity.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((supportEqAlgebraMap k).fderiv_identity.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end ArithmeticProofFramework
