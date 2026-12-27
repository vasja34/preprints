-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.L2Point
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.MeasureMassUnivIntegrableData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Point
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem value_eq_zero_isometry (F : L2Point L) : l2Dist F F = 0 := le_antisymm (by
  simpa using rank_bound_cat0_geometry le_rfl (value_eq_zero_add_bound F le_rfl) (value_eq_zero_add_bound F le_rfl))
  (value_nonneg_cat0_geometry F F)
theorem add_comm_le_antisymm_eq (F G : L2Point L) : l2Dist F G = l2Dist G F := by simp only [l2Dist, add_comm]
private theorem f_eq_g_cat0_geometry {F G : L2Point L} (h : l2Dist F G ≤ 0) : F = G :=
  L2Point.ext (RealValuedLattice.eq_of_rel_add_rel_eq_zero (le_antisymm
    ((rank_bound_measure_mass_univ_integrable_data F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (RealValuedLattice.rank_distance_nonneg _ _)))
theorem add_bound_isometry (F G H : L2Point L) : l2Dist F H ≤ l2Dist F G + l2Dist G H := by
  rcases le_or_gt (l2Dist F G) 0 with h₁ | h₁
  · rw [f_eq_g_cat0_geometry h₁, value_eq_zero_isometry, zero_add]
  rcases le_or_gt (l2Dist G H) 0 with h₂ | h₂
  · rw [f_eq_g_cat0_geometry h₂, value_eq_zero_isometry, add_zero]
  exact add_bound_cat0_geometry F G H h₁ h₂
theorem f_eq_g_isometry {F G : L2Point L} (h : l2Dist F G = 0) : F = G := f_eq_g_cat0_geometry h.le
instance : MetricSpace (L2Point L) where
  dist := l2Dist
  dist_self := value_eq_zero_isometry
  dist_comm := add_comm_le_antisymm_eq
  dist_triangle := add_bound_isometry
  eq_of_dist_eq_zero := f_eq_g_isometry
theorem dist_eq_ioi (F G : L2Point L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftedRelativeRank F G r + shiftedRelativeRank G F r)) := rfl
theorem univ_eq_enn_real (F G : L2Point L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftLattice.rank L) ∧
    (∀ r, shiftedRelativeRank F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, shiftedRelativeRank G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (exists_mass_int F G).imp fun _ h => ⟨h.mass, h.max_identity_det_gt_from_blocks, h.max_identity_measure_mass_univ_integrable_data, h.pow_eq_ioi_measure_mass_univ_integrable_data⟩
theorem integrable_on_ioi (F G : L2Point L) : IntegrableOn (shiftedRelativeRank F G) (Set.Ioi 0) := integrable_on_ioi_add_bound F G
theorem rank_bound (F G : L2Point L) : RealValuedLattice.rankDistance F.pt G.pt ≤ √(ShiftLattice.rank L) * dist F G := rank_bound_measure_mass_univ_integrable_data F G
theorem continuous_integral_identity : Continuous (integralIdentity : L2Point L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(ShiftLattice.rank L)) fun F G =>
    (RealValuedLattice.sub_bound F.pt G.pt).trans (rank_bound F G)).continuous
theorem dist_identity_l2_point (s : ℝ) (F G : L2Point L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [dist_eq_ioi, shiftedRelativeRank, shift_identity_lub_dir, ShiftLattice.shift_identity_l2_point _ s, ShiftLattice.rel_identity_l2_point]
theorem dist_identity_isometry (s : ℝ) (F G : L2Point L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.integralIdentity - G.integralIdentity) + s ^ 2 * ShiftLattice.rank L :=
  shift_eq_integral_identity s F G
theorem dist_eq_ioi_isometry (F H : L2Point L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt)) := by
  have low : ∀ β, val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt) = shiftedRelativeRank F H (-β) := fun β => by
    rw [shiftedRelativeRank, ← ShiftLattice.rel_identity_l2_point β, ← ShiftLattice.shift_add, add_neg_cancel, ShiftLattice.shift_eq_a, RealValuedLattice.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (shiftedRelativeRank F H), neg_zero, show dist F H ^ 2 = _ from pow_eq_ioi_measure_mass_univ_integrable_data F H,
    integral_add (integrable_on_ioi F H) (integrable_on_ioi H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem dist_le_rank {F G : L2Point L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ShiftLattice.shift δ G.pt)
    (h₂ : G.pt ≤ ShiftLattice.shift δ F.pt) : dist F G ≤ δ * √(ShiftLattice.rank L) :=
  rank_bound_cat0_geometry hδ (RealValuedLattice.rel_eq_zero h₁) (RealValuedLattice.rel_eq_zero h₂)
variable {L' : Type*} [Lattice L'] [ShiftLattice L']
theorem isometry_in_proof_isometry (f : L → L') (hi hvImpl hs hb) : Isometry (chainInfEqLeft f hi hvImpl hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [dist_eq_ioi, shiftedRelativeRank, chainInfEqLeft, ← hs, RealValuedLattice.rel, ← hi, hvImpl]
end L2Point

end ArithmeticProofFramework
