-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.Isometry
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.IntegralMajorants
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.InstCompleteSpaceSub
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.OfApply

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
open L2Point ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

private theorem tendsto_gt_at_top_is_lub_le_dist {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => rankDistance (J n) M) atTop (𝓝 0) := by
  have hSupClosureEqSupClosureMin : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => rel_nonneg ..) (fun _ => rel_bound_directed_partial_sups ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', hValSupClosedSupClosure, val'⟩ := exists_is_lub supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact strict_monotone_le (lub.1 hx)⟩
  obtain rfl := lub.unique hValSupClosedSupClosure
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (rank_distance_nonneg ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, is_open_mem_target, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(hSupClosureEqSupClosureMin hx).eventually_lt_const (half_pos hε)] with n hn
  rw [rank_distance_of_le (le n)]
  linarith [sub_eq_rel x (J n), rel_nonneg (J n) x]

variable (F G : L2Point L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem grp_over_eq_enn_real : ∃ M : L2Point L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.submoduleEqTop G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.monotone_gt_shift (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [shift_eq_a] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.monotone_gt_shift (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [shift_eq_a] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := exists_is_lub (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.submoduleEqTop G).pt, by rintro _ ⟨x, hx, rfl⟩; exact strict_monotone_le (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := integrable_on_gt_rel_l2_point (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((ShiftLattice.shift r).monotone (lub.1 (mem_range_self s)))

private theorem dist_bound_is_lub_le_dist {M : L2Point L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : L2Point L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have factorialBound : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos cellInProof start stop sum using fun n : ℕ =>
    add_le_enn_real (continuous_gt_dist F G H τ) (continuous_in_proof_of_apply F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => rankDistance (of_applyInProof F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_gt_at_top_is_lub_le_dist (range_nonempty _) hM (fun n => of_apply_le_enn_real F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => rel_nonneg ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [factorialBound.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n signIdentity one
    obtain ⟨j, hj, is_open_mem_target⟩ := add_bound_integral_majorants (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (rel_bound _ (term_le_of_apply F G τ _ _ hj)).trans ((rel_le_rank_of_apply F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (is_open_mem_target.trans (cellInProof n)) rank_nonneg
  have bound := ((tendsto_gt_log_bound F G H τ).comp factorialBound).add small
  refine le_of_forall_pos_le_add fun ε hε => dist_le_c lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (dist_bound_of_apply F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem is_lub_le_dist : ∃ M : L2Point L,
    IsLUB (range fun s => ShiftLattice.shift (τ * s) F.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (grp_over_eq_enn_real F G hτ).imp fun _ hM => ⟨hM, dist_bound_is_lub_le_dist F G hτ hM⟩

end ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
