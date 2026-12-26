-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.L2Point
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.TendstoAtTop
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.ConvexOnUniv

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open RealValuedLattice ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G H : L2Point L)

theorem value_nonneg_add_bound (r : ℝ) : 0 ≤ shiftedRelativeRank F G r := rel_nonneg _ _

theorem antitone_in_proof_add_bound : Antitone (shiftedRelativeRank F G) := fun _ _ h => rel_bound _ (G.monotone_gt_shift h)

theorem add_bound_shifted_relative_rank (r r' : ℝ) : shiftedRelativeRank F H (r + r') ≤ shiftedRelativeRank F G r + shiftedRelativeRank G H r' := by
  have := rel_bound_trans F.pt (ShiftLattice.shift r G.pt) (ShiftLattice.shift (r + r') H.pt)
  rwa [shift_add, rel_identity_l2_point, ← shift_add] at this

theorem integral_identity_identity_add_bound (r : ℝ) : shiftedRelativeRank F G (-r) = shiftedRelativeRank G F r + (F.integralIdentity - G.integralIdentity) + r * rank L := by
  have h := sub_eq_rel F.pt (ShiftLattice.shift (-r) G.pt)
  have back : ShiftLattice.shift r (ShiftLattice.shift (-r) G.pt) = G.pt := by rw [shift_identity_l2_point, shift_eq_a_l2_point]
  rw [val_shift, ← rel_identity_l2_point r (ShiftLattice.shift (-r) G.pt), back] at h
  simp only [shiftedRelativeRank, integralIdentity]
  linarith

theorem value_eq_zero_add_bound {r : ℝ} (hr : 0 ≤ r) : shiftedRelativeRank F F r = 0 := rel_eq_zero (F.chain r hr)

theorem sub_le_rank {r r' : ℝ} (h : r ≤ r') : shiftedRelativeRank F G r - shiftedRelativeRank F G r' ≤ (r' - r) * rank L := by
  have h₁ := add_bound_shifted_relative_rank F G G r' (-(r' - r))
  rw [integral_identity_identity_add_bound, value_eq_zero_add_bound G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem continuous_in_proof_add_bound : Continuous (shiftedRelativeRank F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg rank_nonneg dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [sub_le_rank F G h]
  · linarith [antitone_in_proof_add_bound F G h]

theorem shift_bound_add_bound {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ' G.pt) + val (ShiftLattice.shift β' F.pt ⊓ ShiftLattice.shift γ G.pt) ≤
    val (ShiftLattice.shift β' F.pt ⊓ ShiftLattice.shift γ' G.pt) + val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt) := by
  have hF := F.monotone_gt_shift hβ
  have hG := G.monotone_gt_shift hγ
  rw [← val_sup_add_val_inf, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (strict_monotone_le (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem shift_eq_integral_identity_add_bound (β γ : ℝ) : val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt) =
    F.integralIdentity + β * rank L - shiftedRelativeRank F G (γ - β) := by
  rw [shiftedRelativeRank, ← rel_identity_l2_point β, ← shift_add, add_sub_cancel, rel, val_shift, integralIdentity, sub_sub_cancel]

theorem convex_on_ici : ConvexOn ℝ univ (shiftedRelativeRank F G) := by
  refine convex_on_univ_cat0_geometry (continuous_in_proof_add_bound F G) fun r h pos => ?_
  have := shift_bound_add_bound F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [shift_eq_integral_identity_add_bound, sub_zero, add_sub_cancel_right] at this
  linarith

theorem integrable_on_gt_ioi_add_bound {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem integrable_on_ioi_add_bound : IntegrableOn (shiftedRelativeRank F G) (Ioi 0) := by
  have mulMemOfReal : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((integrable_on_gt_ioi_add_bound F.integrableOn_rel_pt_shift_base mulMemOfReal).add (integrable_on_gt_ioi_add_bound G.integrableOn_rel_base_shift_pt mulMemOfReal)).mono_nonneg
    (continuous_in_proof_add_bound F G).aestronglyMeasurable (.of_forall (value_nonneg_add_bound F G)) (.of_forall fun r => ?_)
  have := add_bound_shifted_relative_rank F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem tendsto_at_top_add_bound : Tendsto (shiftedRelativeRank F G) atTop (𝓝 0) :=
  tendsto_at_top_cat0_geometry (antitone_in_proof_add_bound F G) (value_nonneg_add_bound F G) (integrable_on_ioi_add_bound F G)

theorem tendsto_gt_rank : Tendsto (fun r => shiftedRelativeRank F G r + r * rank L) atBot (𝓝 (F.integralIdentity - G.integralIdentity)) := by
  have := ((tendsto_at_top_add_bound G F).comp tendsto_neg_atBot_atTop).add_const (F.integralIdentity - G.integralIdentity)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := integral_identity_identity_add_bound F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem value_nonneg_cat0_geometry : 0 ≤ l2Dist F G := Real.sqrt_nonneg _

theorem pow_eq_ioi_measure_mass_univ_integrable_data : l2Dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (shiftedRelativeRank F G r + shiftedRelativeRank G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (value_nonneg_add_bound F G r) (value_nonneg_add_bound G F r)))

theorem pow_bound_in_proof_add_bound {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    l2Dist F H ^ 2 ≤ l2Dist F G ^ 2 / t + l2Dist G H ^ 2 / t' := by
  have int : ∀ F G : L2Point L, IntegrableOn (fun r => shiftedRelativeRank F G r + shiftedRelativeRank G F r) (Ioi 0) := fun F G =>
    (integrable_on_ioi_add_bound F G).add (integrable_on_ioi_add_bound G F)
  have scale : ∀ (F G : L2Point L) {t : ℝ}, 0 < t →
      l2Dist F G ^ 2 / t = 2 * ∫ r in Ioi 0, (shiftedRelativeRank F G (t * r) + shiftedRelativeRank G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => shiftedRelativeRank F G r + shiftedRelativeRank G F r) 0 ht, mul_zero, pow_eq_ioi_measure_mass_univ_integrable_data, smul_eq_mul]
    ring
  have i₁ := integrable_on_gt_ioi_add_bound (int F G) ht
  have i₂ := integrable_on_gt_ioi_add_bound (int G H) ht'
  rw [scale F G ht, scale G H ht', pow_eq_ioi_measure_mass_univ_integrable_data, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := add_bound_shifted_relative_rank F G H (t * r) (t' * r)
  have h₂ := add_bound_shifted_relative_rank H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem add_bound_cat0_geometry (h₁ : 0 < l2Dist F G) (h₂ : 0 < l2Dist G H) : l2Dist F H ≤ l2Dist F G + l2Dist G H := by
  have pos := add_pos h₁ h₂
  have := pow_bound_in_proof_add_bound F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end L2Point
end ArithmeticProofFramework
