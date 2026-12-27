-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.DistIdentity
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.TendstoGeAtTop
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.IsClosedBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
open RadialMetricAction
theorem dist_eval_iff_eq (x y : L2Filtration L) : x ⊞₂ y = convolution x y := by
  have left : dist x (dilate (1 / 2) (convolution x y)) ≤ 1 / 2 * dist x y := (IntegralMapAemeasurableTheory.dist_identity_l2_filtrations x y).le
  have right : dist (dilate (1 / 2) (convolution x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, convolution_comm, IntegralMapAemeasurableTheory.dist_identity_l2_filtrations, dist_comm]; linarith
  rw [box, IsCompleteCAT0.mid, ← IsCompleteCAT0.p_identity (by norm_num) left right, ← arithmetic_action_left_mul_matrix, ← mul_smul]
  norm_num
theorem step_eq_icc (x y : L2Filtration L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [dist_eval_iff_eq, step_eq_iio_submodule_membership]
theorem low_identity (x y : L2Filtration L) : conePairing x y = ∫ p, p.1 * p.2 ∂jointRankMeasure x y := by
  rw [conePairing, radius, radius, const_identity_top_comap_bound_const_data, IntegralMapAemeasurableTheory.dist_identity_l2_filtration, IntegralMapAemeasurableTheory.dist_identity_l2_filtration, IntegralMapAemeasurableTheory.dist_eq_add_dist_identity, ← mixedMoment]
  ring
theorem measure_identity_is_closed_membership (x y : L2Filtration L) : (x ⊞₂ y).rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := by
  rw [dist_eval_iff_eq, add_identity_mul_mem_of_real]
theorem ioi_deg_bound_is_closed_membership (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : L2Filtration L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) := by
  rw [dist_eval_iff_eq]
  exact deg_bound_in_proof_frame_pre deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem lipschitz_with_gt_lam (A : ℝ≥0) : LipschitzWith 1 (truncate A : L2Filtration L → L2Filtration L) := IntegralMapAemeasurableTheory.lipschitz_with_gt_lam A
theorem dist_eq_max (A : ℝ≥0) (x : L2Filtration L) : dist x (x.truncate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.rankMeasure :=
  IntegralMapAemeasurableTheory.dist_eq_max A x
theorem dist_le_mul_is_closed_membership {δ θ : ℝ} (hδ : 0 < δ) (x : L2Filtration L) : dist x (x.discretize δ θ hδ) ≤ δ * √(totalRank L) :=
  IntegralMapAemeasurableTheory.dist_discretize_le hδ x
theorem ioi_deg_bound (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : L2Filtration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [dist_eval_iff_eq]
  exact ⟨deg_bound_in_proof_frame_pre deg P h0 sup hx hy hx' hy', step_mem_s hx hx' hy'⟩
theorem box_inclusion {x x' y y' : L2Filtration L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [dist_eval_iff_eq, dist_eval_iff_eq]; exact IntegralMapAemeasurableTheory.inf_le_inf_step_bound_le h h'
theorem prod_identity_gaussian_models (x y : L2Filtration L) : jointRankMeasure x (x ⊞₂ y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2) := by
  rw [dist_eval_iff_eq, eval_iff_eq_measure]
theorem const_eq_nat_abs (x : L2Filtration L) (c : ℝ) : x ⊞₂ const c = x.shift c := by rw [dist_eval_iff_eq, IntegralMapAemeasurableTheory.const_eq_nat_abs_add_identity]
theorem nat_abs_identity_is_closed_membership (x y : L2Filtration L) (c : ℝ) : x.shift c ⊞₂ y = (x ⊞₂ y).shift c := by
  rw [dist_eval_iff_eq, dist_eval_iff_eq, IntegralMapAemeasurableTheory.nat_abs_identity_add_identity]
theorem add_identity_l2_filtration (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (x : L2Filtration L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [dist_eval_iff_eq, IntegralMapAemeasurableTheory.add_identity_l2_filtrations]
theorem add_identity_is_closed_membership (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (V x : L2Filtration L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [dist_eval_iff_eq, dist_eval_iff_eq, dist_eval_iff_eq, IntegralMapAemeasurableTheory.add_identity_primes_pmin_log_pmin_data]
theorem monotone_id_eq_x (h : PrimesPminLogPminData id) (x : L2Filtration L) : comp id h x = x := IntegralMapAemeasurableTheory.monotone_id_eq_x h x
theorem max_min_eq (t : ℝ≥0) (h : PrimesPminLogPminData fun a => t * a) (x : L2Filtration L) : t • x = comp _ h x := IntegralMapAemeasurableTheory.eval_iff_eq_mul_gt t h x
theorem step_identity_le_max_left_eq (A : ℝ≥0) (h : PrimesPminLogPminData fun a => max (-A) (min A a)) (x : L2Filtration L) : truncate A x = comp _ h x :=
  IntegralMapAemeasurableTheory.step_identity_le_max_left_eq A h x
theorem dist_eq_integral (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (x : L2Filtration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.rankMeasure := IntegralMapAemeasurableTheory.dist_eq_integral φ ψ hφ hψ x
theorem lipschitz_with_in_proof_tendsto_ge_at_top {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : L2Filtration L → L2Filtration L) := IntegralMapAemeasurableTheory.lipschitz_with_in_proof_tendsto_ge_at_top h hK
theorem tendsto_ge_at_top (x : L2Filtration L) : Tendsto (fun A : ℝ≥0 => truncate A x) atTop (𝓝 x) := IntegralMapAemeasurableTheory.tendsto_ge_at_top x
theorem dist_le_mul_tendsto_ge_at_top {x y : L2Filtration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.shift δ) (h₂ : y ≤ x.shift δ) :
    dist x y ≤ δ * √(totalRank L) := IntegralMapAemeasurableTheory.dist_le_mul_tendsto_ge_at_top hδ h₁ h₂
theorem is_closed_bound : IsClosed {p : L2Filtration L × L2Filtration L | p.1 ≤ p.2} := IntegralMapAemeasurableTheory.is_closed_bound
theorem is_closed_membership {S : Set L} (hS : RealValuedLattice.rankClosure S ⊆ S) : IsClosed {x : L2Filtration L | ∀ a, x.step a ∈ S} :=
  IntegralMapAemeasurableTheory.is_closed_membership hS
end L2Filtration

end ArithmeticProofFramework
