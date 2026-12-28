-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.RadialMetricAction
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
open IsCompleteCAT0

section Metric
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem value_eq_zero_distance_under_scaling (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem value_nonneg (x : X) : 0 ≤ radius x := dist_nonneg

theorem value_eq_zero_ideal_eq_log : radius (0 : X) = 0 := dist_self _

theorem valuation_identity_distance_under_scaling (a : ℝ≥0) (x : X) : radius (a • x) = a * radius x := by
  rw [radius, radius, ← dist_smul_eq_mul, value_eq_zero_distance_under_scaling]

theorem matrix_identity (x y : X) : conePairing x y = conePairing y x := by rw [conePairing, conePairing, dist_comm, add_comm]

theorem matrix_eq_pow (x : X) : conePairing x x = radius x ^ 2 := by simp [conePairing]

theorem matrix_eq_zero (x : X) : conePairing x 0 = 0 := by simp [conePairing, radius]

theorem matrix_eq_zero_distance_under_scaling (x : X) : conePairing 0 x = 0 := by rw [matrix_identity, matrix_eq_zero]

theorem integrable_on_eq_ioi (x y : X) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by rw [conePairing]; ring

theorem x_eq_y {x y : X} (h : radius x ^ 2 + radius y ^ 2 ≤ 2 * conePairing x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [integrable_on_eq_ioi]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem continuous_ge : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← dist_smul_eq_mul, ← dist_smul_smul_eq_abs_sub]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem matrix_identity_pow_eq_matrix (a : ℝ≥0) (x y : X) : conePairing (a • x) (a • y) = a ^ 2 * conePairing x y := by
  rw [conePairing, conePairing, valuation_identity_distance_under_scaling, valuation_identity_distance_under_scaling, dist_smul_eq_mul]; ring

end Metric

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem isometry_smul_closure_eq (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • geodesicPoint x y t = geodesicPoint (a • x) (a • y) t := by
  refine p_identity ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [dist_smul_eq_mul, dist_smul_eq_mul, dist_identity_priority_normed_add_comm_group x y ht]; ring
  · rw [dist_smul_eq_mul, dist_smul_eq_mul, dist_identity_metric_space_mid_theory x y ht]; ring

theorem p_identity_le_of_eq_eq (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    geodesicPoint (a • x) (b • x) t = c • x := by
  refine (p_identity ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [dist_smul_smul_eq_abs_sub, dist_smul_smul_eq_abs_sub, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [dist_smul_smul_eq_abs_sub, dist_smul_smul_eq_abs_sub, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem zero_smul_one_smul_eq (x : X) {t : ℝ≥0} (ht : t ≤ 1) : geodesicPoint 0 x t = t • x := by
  have := p_identity_le_of_eq_eq x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem matrix_bound_pow_eq_matrix {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * conePairing x y ≤ conePairing (a • x) y := by
  have h := dist_sq_geodesic_point_le 0 x y (t := a) ⟨a.2, ha⟩
  rw [zero_smul_one_smul_eq x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [conePairing, conePairing, valuation_identity_distance_under_scaling]
  simp only [radius]
  linarith

theorem matrix_identity_pow_eq_matrix_cat0_geometry {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', matrix_eq_zero_distance_under_scaling]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (matrix_bound_pow_eq_matrix ha x y)
  have h := matrix_bound_pow_eq_matrix ha y (a • x)
  rw [matrix_identity_pow_eq_matrix, matrix_identity y, matrix_identity y] at h
  linarith

theorem matrix_identity_ideal_ind_rename_bind_data (a : ℝ≥0) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  rcases le_total a 1 with ha | ha
  · exact matrix_identity_pow_eq_matrix_cat0_geometry ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := matrix_identity_pow_eq_matrix_cat0_geometry (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem matrix_identity_cat0_geometry (a : ℝ≥0) (x y : X) : conePairing x (a • y) = a * conePairing x y := by
  rw [matrix_identity, matrix_identity_ideal_ind_rename_bind_data, matrix_identity]

theorem matrix_identity_zero_smul_metric_space_theory (a b : ℝ≥0) (x y : X) : conePairing (a • x) (b • y) = a * b * conePairing x y := by
  rw [matrix_identity_ideal_ind_rename_bind_data, matrix_identity_cat0_geometry, mul_assoc]

theorem a_nonpos_one_ne_zero {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem matrix_in_proof_distance_under_scaling (z : X) : IsGeodesicallyConcave (conePairing z) := fun x y t ht => by
  refine sub_nonpos.1 (a_nonpos_one_ne_zero (C := ((1 - t) * radius x ^ 2 + t * radius y ^ 2 - t * (1 - t) * dist x y ^ 2
    - radius (geodesicPoint x y t) ^ 2) / 2) fun T => ?_)
  have h := dist_sq_geodesic_point_le x y (T • z) ht
  simp only [integrable_on_eq_ioi (T • z), matrix_identity_ideal_ind_rename_bind_data] at h
  linarith

theorem pow_eq_matrix_cat0_geometry (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    radius (geodesicPoint x y t) ^ 2 = (1 - t) ^ 2 * radius x ^ 2 + t ^ 2 * radius y ^ 2 + 2 * t * (1 - t) * conePairing x y := by
  have hxy := integrable_on_eq_ioi x y
  apply le_antisymm
  · have h := dist_sq_geodesic_point_le x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [radius] at h ⊢
    linarith
  · have h₁ := matrix_in_proof_distance_under_scaling x x y t ht
    have h₂ := integrable_on_eq_ioi x (geodesicPoint x y t)
    rw [dist_identity_priority_normed_add_comm_group x y ht, mul_pow, hxy] at h₂
    rw [matrix_eq_pow] at h₁
    linarith

end ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
