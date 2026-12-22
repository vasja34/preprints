-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.AddBound
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralLeReal

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open RealValuedLattice ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

structure MeasureMassUnivIntegrableData (F G : L2Point L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.integralIdentity - G.integralIdentity
  max_identity_det_gt_from_blocks : ∀ r, shiftedRelativeRank F G r = ∫ a, max (a - r) 0 ∂μ

theorem exists_mass_int (F G : L2Point L) : ∃ μ, MeasureMassUnivIntegrableData F G μ := by
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    IntegrableConstIsFiniteMeasureTheory.univ_eq_enn_real_integral_le_real (convex_on_ici F G) (tendsto_at_top_add_bound F G) (tendsto_gt_rank F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace MeasureMassUnivIntegrableData
variable {F G : L2Point L} {μ : Measure ℝ} (h : MeasureMassUnivIntegrableData F G μ)
include h

theorem is_finite_measure_in_proof_measure_mass_univ_integrable_data : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem real_eq_rank : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal rank_nonneg]

theorem max_identity_measure_mass_univ_integrable_data (r : ℝ) : shiftedRelativeRank G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.is_finite_measure_in_proof_measure_mass_univ_integrable_data
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (IntegrableConstIsFiniteMeasureTheory.integrable_gt_volume h.integrable _) lin, ← h.max_identity_det_gt_from_blocks,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.real_eq_rank, integral_identity_identity_add_bound, smul_eq_mul]
  ring

theorem integrable_eq_integral_measure_mass_univ_integrable_data (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ l2Dist (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.is_finite_measure_in_proof_measure_mass_univ_integrable_data
  have e₁ : ∀ r, shiftedRelativeRank (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : shiftedRelativeRank (F.shift s) G r = shiftedRelativeRank F G (r - s) := by
      rw [shiftedRelativeRank, shiftedRelativeRank, ← rel_identity_l2_point s F.pt, ← shift_add, add_sub_cancel, shift_identity_lub_dir]
    simp only [this, h.max_identity_det_gt_from_blocks, sub_sub_eq_add_sub]
  have e₂ : ∀ r, shiftedRelativeRank G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : shiftedRelativeRank G (F.shift s) r = shiftedRelativeRank G F (s + r) := by rw [shiftedRelativeRank, shiftedRelativeRank, shift_identity_lub_dir, ← shift_add, add_comm]
    simp only [this, h.max_identity_measure_mass_univ_integrable_data, neg_add', sub_sub]
  have key := IntegrableConstIsFiniteMeasureTheory.integrable_eq_ioi (X := fun a => a + s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [pow_eq_ioi_measure_mass_univ_integrable_data]
  exact (key ((integrable_on_ioi_add_bound _ _).add (integrable_on_ioi_add_bound _ _))).imp_right .symm

theorem integrable_gt_measure_measure_mass_univ_integrable_data : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.integrable_eq_integral_measure_mass_univ_integrable_data 0).1

theorem pow_eq_ioi_measure_mass_univ_integrable_data : l2Dist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := L2Point.ext (shift_eq_a _)
  simpa only [add_zero, zero] using (h.integrable_eq_integral_measure_mass_univ_integrable_data 0).2

end MeasureMassUnivIntegrableData

theorem shift_eq_integral_identity (s : ℝ) (F G : L2Point L) :
    l2Dist (F.shift s) G ^ 2 = l2Dist F G ^ 2 + 2 * s * (F.integralIdentity - G.integralIdentity) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := exists_mass_int F G
  have := h.is_finite_measure_in_proof_measure_mass_univ_integrable_data
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have dist_bound_mul_mem_of_real : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.integrable_gt_measure_measure_mass_univ_integrable_data.add lin
  rw [(h.integrable_eq_integral_measure_mass_univ_integrable_data s).2, e, integral_add dist_bound_mul_mem_of_real (integrable_const _), integral_add h.integrable_gt_measure_measure_mass_univ_integrable_data lin,
    integral_const_mul, integral_const, h.mean, h.real_eq_rank, h.pow_eq_ioi_measure_mass_univ_integrable_data, smul_eq_mul, mul_comm (rank L)]

theorem rank_bound_measure_mass_univ_integrable_data (F G : L2Point L) : rankDistance F.pt G.pt ≤ √(rank L) * l2Dist F G := by
  obtain ⟨μ, h⟩ := exists_mass_int F G
  have := h.is_finite_measure_in_proof_measure_mass_univ_integrable_data
  have e : rankDistance F.pt G.pt = ∫ a, |a| ∂μ := by
    have : rankDistance F.pt G.pt = shiftedRelativeRank F G 0 + shiftedRelativeRank G F 0 := by simp only [shiftedRelativeRank, shift_eq_a, rank_distance_eq_rel_add_rel]
    rw [this, h.max_identity_det_gt_from_blocks, h.max_identity_measure_mass_univ_integrable_data, ← integral_add (IntegrableConstIsFiniteMeasureTheory.integrable_gt_volume h.integrable 0)
      (IntegrableConstIsFiniteMeasureTheory.integrable_gt_volume (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := IntegrableConstIsFiniteMeasureTheory.integral_le_real h.integrable h.integrable_gt_measure_measure_mass_univ_integrable_data
  rwa [← e, h.real_eq_rank, ← h.pow_eq_ioi_measure_mass_univ_integrable_data, Real.sqrt_sq (value_nonneg_cat0_geometry F G)] at cs

theorem rank_bound_cat0_geometry {F G : L2Point L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : shiftedRelativeRank F G δ = 0) (h₂ : shiftedRelativeRank G F δ = 0) :
    l2Dist F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exists_mass_int F G
  have := h.is_finite_measure_in_proof_measure_mass_univ_integrable_data
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (IntegrableConstIsFiniteMeasureTheory.integrable_gt_volume h.integrable δ)).1 ((h.max_identity_det_gt_from_blocks δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (IntegrableConstIsFiniteMeasureTheory.integrable_gt_volume (X := fun a => -a) h.integrable.neg δ)).1 ((h.max_identity_measure_mass_univ_integrable_data δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.integrable_gt_measure_measure_mass_univ_integrable_data (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.real_eq_rank, ← h.pow_eq_ioi_measure_mass_univ_integrable_data, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt rank_nonneg, mul_comm]

end L2Point
end ArithmeticProofFramework
