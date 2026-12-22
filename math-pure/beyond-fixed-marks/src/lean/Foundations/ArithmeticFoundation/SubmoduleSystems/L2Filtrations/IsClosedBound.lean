-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.StrictMonoGtStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]
open RealValuedLattice

theorem step_strict_bound_is_closed_bound (x : L2Filtration L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, rankDistance (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have ballContinuousAt := CompleteRankLattice.is_glb_gt dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at ballContinuousAt
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := ballContinuousAt.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := strict_monotone_le (x.anti h₁.le)
  rw [rank_distance_of_le (x.anti h₂.le)]
  linarith

theorem is_closed_membership {S : Set L} (hS : rankClosure S ⊆ S) : IsClosed {x : L2Filtration L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := strict_mono_gt_step lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [sup_comm_inf_comm_eq]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, is_open_mem_target⟩ := step_strict_bound_is_closed_bound y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, is_open_mem_target⟩

theorem is_closed_bound : IsClosed {p : L2Filtration L × L2Filtration L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, hLimFstNhds⟩ := strict_mono_gt_step lim.fst_nhds
  obtain ⟨m, hm, hLimSndNhds⟩ := strict_mono_gt_step (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [hLimFstNhds, hLimSndNhds] with a h₁ h₂
    exact x_le_y_directed_partial_sups (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact c_bound_comp_step (Measure.dense_of_ae le) fun _ h => h

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
