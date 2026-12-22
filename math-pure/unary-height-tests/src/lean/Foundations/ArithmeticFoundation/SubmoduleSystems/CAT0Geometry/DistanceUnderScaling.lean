-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.RadialMetricAction
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.DistLePow
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
section Metric
omit [IsCompleteCAT0 X]
theorem dist_identity (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := dist_smul_eq_mul a x y
@[simp] theorem value_eq_zero_radial_metric_action (x : X) : (0 : ℝ≥0) • x = 0 := zero_smul' x
@[simp] theorem value_eq_zero_distance_under_scaling (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← value_eq_zero_radial_metric_action (0 : X), ← mul_smul, mul_zero]
theorem value_nonneg (x : X) : 0 ≤ radius x := dist_nonneg
@[simp] theorem value_eq_zero_ideal_eq_log : radius (0 : X) = 0 := dist_self _
theorem iff_dist_eq_zero_dist_identity {x : X} : radius x = 0 ↔ x = 0 := dist_eq_zero
theorem valuation_identity_distance_under_scaling (a : ℝ≥0) (x : X) : radius (a • x) = a * radius x := by
  rw [radius, radius, ← dist_identity, value_eq_zero_distance_under_scaling]
theorem matrix_identity (x y : X) : conePairing x y = conePairing y x := by rw [conePairing, conePairing, dist_comm, add_comm]
theorem matrix_eq_pow (x : X) : conePairing x x = radius x ^ 2 := by simp [conePairing]
@[simp] theorem matrix_eq_zero (x : X) : conePairing x 0 = 0 := by simp [conePairing, radius]
@[simp] theorem matrix_eq_zero_distance_under_scaling (x : X) : conePairing 0 x = 0 := by rw [matrix_identity, matrix_eq_zero]
theorem integrable_on_eq_ioi (x y : X) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by rw [conePairing]; ring
theorem matrix_le_mul (x y : X) : |conePairing x y| ≤ radius x * radius y := by
  have h₁ : dist x y ≤ radius x + radius y := dist_triangle_right x y 0
  have h₂ : |radius x - radius y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), value_nonneg x, value_nonneg y]) h₁
  have h₄ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), abs_nonneg (radius x - radius y)]) h₂
  rw [sq_abs] at h₄
  rw [conePairing, abs_le]
  constructor <;> nlinarith
theorem continuous_gt_matrix : Continuous fun p : X × X => conePairing p.1 p.2 := by unfold conePairing radius; fun_prop
theorem continuous_ge : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := ZeroSmulMetricSpaceTheory.continuous_ge
theorem matrix_identity_distance_under_scaling {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0) (x y : X) :
    conePairing (f x) (f y) = conePairing x y := by simp only [conePairing, radius, ← h0, hf.dist_eq]
end Metric
theorem matrix_identity_zero_smul_metric_space_theory (a b : ℝ≥0) (x y : X) : conePairing (a • x) (b • y) = a * b * conePairing x y := ZeroSmulMetricSpaceTheory.matrix_identity_zero_smul_metric_space_theory a b x y
theorem matrix_bound (z x y : X) : conePairing z x + conePairing z y ≤ conePairing z (x ⊞₂ y) := ZeroSmulMetricSpaceTheory.matrix_bound z x y
theorem pow_eq_matrix (x y : X) : radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 + 2 * conePairing x y := ZeroSmulMetricSpaceTheory.pow_eq_matrix x y
theorem dist_bound (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := ZeroSmulMetricSpaceTheory.dist_bound x y x' y'
theorem dist_identity_distance_under_scaling (x y : X) : dist x (x ⊞₂ y) = radius y := ZeroSmulMetricSpaceTheory.dist_identity_distance_under_scaling x y
theorem matrix_le_dist_cat0_geometry (x x' y y' : X) : conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := ZeroSmulMetricSpaceTheory.matrix_le_dist_cat0_geometry x x' y y'
theorem SmulBoxMatrixInfixlData.elim_in_proof {K : Set X} (h : SmulBoxMatrixInfixlData K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := ZeroSmulMetricSpaceTheory.box_matrix_identity_eq h hx hy hz
theorem box_mid_identity_eq (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, IsCompleteCAT0.mid_identity_priority_normed_add_comm_group]
@[simp] theorem box_eq_top (x : X) : x ⊞₂ 0 = x := ZeroSmulMetricSpaceTheory.box_eq_top x
@[simp] theorem x_identity (x : X) : 0 ⊞₂ x = x := by rw [box_mid_identity_eq, box_eq_top]
theorem box_identity (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := ZeroSmulMetricSpaceTheory.box_identity a x y
theorem add_identity_distance_under_scaling (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := ZeroSmulMetricSpaceTheory.add_identity_distance_under_scaling a b x
theorem isometry_smul_closure_eq (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • IsCompleteCAT0.geodesicPoint x y t = IsCompleteCAT0.geodesicPoint (a • x) (a • y) t := ZeroSmulMetricSpaceTheory.isometry_smul_closure_eq a x y ht
theorem to_nn_real_identity_distance_under_scaling (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsCompleteCAT0.geodesicPoint x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := ZeroSmulMetricSpaceTheory.to_nn_real_identity_distance_under_scaling x y ht
theorem mid_identity (x y : X) : IsCompleteCAT0.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  rw [box, ← mul_smul]; norm_num
theorem matrix_le_dist (x y y' : X) : conePairing x y - conePairing x y' ≤ radius x * dist y y' := by
  have := matrix_le_dist_cat0_geometry x 0 y y'
  rwa [matrix_eq_zero_distance_under_scaling, matrix_eq_zero_distance_under_scaling, sub_zero, add_zero] at this
theorem matrix_le_dist_distance_under_scaling (x y y' : X) : |conePairing x y - conePairing x y'| ≤ radius x * dist y y' :=
  abs_sub_le_iff.2 ⟨matrix_le_dist x y y', dist_comm y y' ▸ matrix_le_dist x y' y⟩
theorem matrix_identity_ideal_ind_rename_bind_data (a : ℝ≥0) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  simpa using matrix_identity_zero_smul_metric_space_theory a 1 x y
theorem matrix_identity_cat0_geometry (a : ℝ≥0) (x y : X) : conePairing x (a • y) = a * conePairing x y := by
  simpa using matrix_identity_zero_smul_metric_space_theory 1 a x y
theorem matrix_in_proof_distance_under_scaling (z : X) : IsCompleteCAT0.IsGeodesicallyConcave (conePairing z) := ZeroSmulMetricSpaceTheory.matrix_in_proof_distance_under_scaling z
theorem continuous_gt : Continuous fun p : X × X => p.1 ⊞₂ p.2 := ZeroSmulMetricSpaceTheory.continuous_gt
theorem w_identity {w x y : X} (h : radius w ≤ radius (x ⊞₂ y)) (h' : radius (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) :
    w = x ⊞₂ y := ZeroSmulMetricSpaceTheory.w_identity h h'
theorem box_mid_eq {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  rw [box, hs, IsCompleteCAT0.mid, IsCompleteCAT0.icc_dist_eq hf h (by norm_num)]; rfl
theorem proj_identity_distance_under_scaling {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) :
    IsCompleteCAT0.IsGeodesicallyConvex K := fun x hx y hy t ht => by
  rw [to_nn_real_identity_distance_under_scaling x y ht]; exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem k_membership_distance_under_scaling {K : Set X} (h : IsCompleteCAT0.IsGeodesicallyConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K := hs _ _ (h x hx y hy _ (by norm_num))
theorem proj_identity_tendsto_lim_under_eq_ge {K : Set X} (h : IsCompleteCAT0.IsClosedConvexNonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    conePairing z (IsCompleteCAT0.proj K z) = radius (IsCompleteCAT0.proj K z) ^ 2 ∧ ∀ u ∈ K, conePairing z u ≤ conePairing (IsCompleteCAT0.proj K z) u :=
  ZeroSmulMetricSpaceTheory.proj_identity_tendsto_lim_under_eq_ge h hs z
theorem sum_eq_pow [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * conePairing (x i) u ≤ conePairing (IsCompleteCAT0.distBoundInter s w x) u) ∧
      ∑ i ∈ s, w i * conePairing (x i) (IsCompleteCAT0.distBoundInter s w x) = radius (IsCompleteCAT0.distBoundInter s w x) ^ 2 := ZeroSmulMetricSpaceTheory.sum_eq_pow s w x h0 h1
theorem add_identity_is_complete_cat0 (x : ℕ → X) (n : ℕ) : IsCompleteCAT0.distLimUnder x n = ((n : ℝ≥0) + 1)⁻¹ • succBoxMem x (n + 1) :=
  ZeroSmulMetricSpaceTheory.add_identity_is_complete_cat0 x n
theorem range_le_matrix (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, conePairing z (x i) ≤ conePairing z (succBoxMem x n) :=
  ZeroSmulMetricSpaceTheory.range_le_matrix z x n
theorem antitone_ge_dist (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ZeroSmulMetricSpaceTheory.antitone_ge_dist V x y
theorem mul_comm_matrix_ge (x : X) : IsCompleteCAT0.DistLimUnderCondition (fun t : ℝ≥0 => t • x) (radius x) := fun s t => by
  rw [dist_smul_smul_eq_abs_sub, mul_comm]; rfl
theorem tendsto_lim_under_eq_ge (x n : X) : IsCompleteCAT0.limUnderAtTop (fun t : ℝ≥0 => t • x) n = conePairing x n := ZeroSmulMetricSpaceTheory.tendsto_lim_under_eq_ge x n
end RadialMetricAction

end ArithmeticProofFramework
