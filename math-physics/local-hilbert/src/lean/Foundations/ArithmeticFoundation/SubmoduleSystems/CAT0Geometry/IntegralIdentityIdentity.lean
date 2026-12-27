-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.Isometry
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.IsLUBLeDist
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.InstCompleteSpaceSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Point
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem icc_have_i : IsCompleteCAT0 (L2Point L) where
  toCompleteSpace := LatticeIntegralIntervalSubLeftTheory.inst_complete_space_sub
  exists_mid_dist_sq_le F G := by
    obtain ⟨M, -, cn⟩ := LatticeIntegralIntervalSubLeftTheory.is_lub_le_dist F G (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨M, fun H => by linarith [cn H]⟩
instance : IsCompleteCAT0 (L2Point L) := icc_have_i
theorem is_lub_gt_shift (F G : L2Point L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ShiftLattice.shift (τ * s) F.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) G.pt)
    (IsCompleteCAT0.geodesicPoint F G τ).pt := by
  obtain ⟨M, lub, cn⟩ := LatticeIntegralIntervalSubLeftTheory.is_lub_le_dist F G h
  have h₁ := cn F
  have h₂ := cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M, dist_comm G F] at h₂
  rwa [← IsCompleteCAT0.p_identity h (p := M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
theorem integral_identity_identity_cat0_geometry (F G : L2Point L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (IsCompleteCAT0.geodesicPoint F G τ).integralIdentity = (1 - τ) * F.integralIdentity + τ * G.integralIdentity := by
  by_contra ne
  set M := IsCompleteCAT0.geodesicPoint F G τ
  set e := (1 - τ) * F.integralIdentity + τ * G.integralIdentity - M.integralIdentity with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := IsCompleteCAT0.dist_sq_geodesic_point_le F G (F.shift s) h
    rw [dist_identity_isometry, dist_identity_isometry, dist_identity_isometry, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem integral_identity_identity_geometry_place {c : ℝ} (ne : ∃ F : L2Point L, F.integralIdentity = c) : IsCompleteCAT0.IsClosedConvexNonempty {F : L2Point L | F.integralIdentity = c} where
  closed := isClosed_eq continuous_integral_identity continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [integral_identity_identity_cat0_geometry F G h, hF, hG]; ring
  ne := ne
end L2Point

end ArithmeticProofFramework
