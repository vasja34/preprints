-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.SubmoduleEqTop
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.IntegralMajorants

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
open L2Point ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

theorem shift_identity_inst_complete_space_sub (s : ℝ) (a b : L) : rankDistance (ShiftLattice.shift s a) (ShiftLattice.shift s b) = rankDistance a b := by
  rw [rank_distance_eq_rel_add_rel, rank_distance_eq_rel_add_rel, rel_identity_l2_point, rel_identity_l2_point]

theorem rel_le_add_inst_complete_space_sub (a a' b b' : L) : |rel a b - rel a' b'| ≤ rankDistance a a' + rankDistance b b' := by
  have h₁ := rel_bound_trans a a' b
  have h₂ := rel_bound_trans a' b' b
  have h₃ := rel_bound_trans a' a b'
  have h₄ := rel_bound_trans a b b'
  rw [rank_distance_eq_rel_add_rel, rank_distance_eq_rel_add_rel, abs_le]
  constructor <;> linarith [rel_nonneg a a', rel_nonneg a' a, rel_nonneg b b', rel_nonneg b' b]

private theorem integrable_on_bound {A : ℕ → L2Point L} {a : L} (lim : Tendsto (fun n => rankDistance (A n).pt a) atTop (𝓝 0))
    (H : L2Point L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (ShiftLattice.shift r a) + rel a (ShiftLattice.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (ShiftLattice.shift r a) + rel a (ShiftLattice.shift r H.pt)) ≤ c / 2 := by
  refine integrable_le_c (f := fun n r => shiftedRelativeRank H (A n) r + shiftedRelativeRank (A n) H r)
    (fun n => (integrable_on_ioi ..).add (integrable_on_ioi ..))
    (fun n r => add_nonneg (value_nonneg_det_gt_from_blocks ..) (value_nonneg_det_gt_from_blocks ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [dist_eq_submodule] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, shiftedRelativeRank, value_eq_zero_directed_partial_sups, zero_add, shift_identity_inst_complete_space_sub] using
      rel_le_add_inst_complete_space_sub H.pt H.pt (ShiftLattice.shift r (A n).pt) (ShiftLattice.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, shiftedRelativeRank, value_eq_zero_directed_partial_sups, add_zero] using
      rel_le_add_inst_complete_space_sub (A n).pt a (ShiftLattice.shift r H.pt) (ShiftLattice.shift r H.pt)

theorem dist_le_c {A : ℕ → L2Point L} {B : L2Point L} (lim : Tendsto (fun n => rankDistance (A n).pt B.pt) atTop (𝓝 0))
    (H : L2Point L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  have := (integrable_on_bound lim H hc).2
  rw [dist_eq_submodule]
  simp only [shiftedRelativeRank]
  linarith

theorem a_identity_inst_complete_space_sub {A : ℕ → L2Point L} {a : L} (lim : Tendsto (fun n => rankDistance (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : L2Point L, B.pt = a := by
  have chain : ∀ s, 0 ≤ s → a ≤ ShiftLattice.shift s a := fun s hs =>
    x_le_y_directed_partial_sups (b := fun n => ShiftLattice.shift s (A n).pt) lim (by simpa only [shift_identity_inst_complete_space_sub] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (integrable_on_bound lim o hc).1
  exact ⟨⟨a, chain, integrable_on_gt_rel_submodule_eq_top _ base_le_shift int fun r => le_add_of_nonneg_left (rel_nonneg ..),
    integrable_on_gt_rel_submodule_eq_top _ chain int fun r => le_add_of_nonneg_right (rel_nonneg ..)⟩, rfl⟩

theorem inst_complete_space_sub : CompleteSpace (L2Point L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have rangeBoundTendstoGtAtTop := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := exists_lim_sig (fun n => (A n).pt) fun ε hε => by
    have pos : 0 < √(rank L) + 1 := by positivity
    obtain ⟨k, hk⟩ := rangeBoundTendstoGtAtTop (ε / (√(rank L) + 1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (rank_bound ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := a_identity_inst_complete_space_sub lim (c := R ^ 2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := rangeBoundTendstoGtAtTop (ε / 2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := dist_le_c lim (A n) (c := (ε / 2) ^ 2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)

end ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
