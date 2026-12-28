-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
open IsCompleteCAT0

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem lattice_iff_den : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem box_mid_identity_eq (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, mid_identity_priority_normed_add_comm_group]

theorem matrix_bound (z x y : X) : conePairing z x + conePairing z y ≤ conePairing z (x ⊞₂ y) := by
  have h := matrix_in_proof_distance_under_scaling z x y _ lattice_iff_den
  rw [box, matrix_identity_cat0_geometry, mid, NNReal.coe_ofNat]
  linarith

theorem pow_eq_matrix (x y : X) : radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 + 2 * conePairing x y := by
  rw [box, valuation_identity_distance_under_scaling, mul_pow, mid, pow_eq_matrix_cat0_geometry x y lattice_iff_den, NNReal.coe_ofNat]; ring

theorem dist_bound (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := dist_geodesic_point_le x y x' y' lattice_iff_den
  rw [box, box, dist_smul_eq_mul, mid, mid, NNReal.coe_ofNat]
  linarith

theorem matrix_identity_cone_pairing (x y : X) : conePairing x (x ⊞₂ y) = radius x ^ 2 + conePairing x y := by
  have h := integrable_on_eq_ioi x (geodesicPoint x y (1 / 2))
  rw [dist_identity_priority_normed_add_comm_group x y lattice_iff_den, mul_pow, integrable_on_eq_ioi x y, pow_eq_matrix_cat0_geometry x y lattice_iff_den] at h
  rw [box, matrix_identity_cat0_geometry, mid, NNReal.coe_ofNat]
  linarith

theorem dist_identity_distance_under_scaling (x y : X) : dist x (x ⊞₂ y) = radius y := by
  rw [← pow_left_inj₀ dist_nonneg (value_nonneg y) two_ne_zero, integrable_on_eq_ioi, matrix_identity_cone_pairing, pow_eq_matrix]; ring

theorem matrix_le_dist_cat0_geometry (x x' y y' : X) : conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := by
  have h := dist_bound_mul_mem_of_real x x' y y'
  simp only [integrable_on_eq_ioi] at h
  linarith

theorem continuous_gt : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (dist_bound _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem w_identity {w x y : X} (h : radius w ≤ radius (x ⊞₂ y)) (h' : radius (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (value_nonneg w) h 2
  have h₂ := matrix_bound w x y
  exact x_eq_y (by linarith)

theorem w_identity_box_matrix_identity_eq {w x y : X} (h : radius w ^ 2 ≤ radius (x ⊞₂ y) ^ 2) (h' : radius (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) :
    w = x ⊞₂ y := w_identity (le_of_sq_le_sq h (value_nonneg _)) h'

theorem box_identity (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← isometry_smul_closure_eq a x y lattice_iff_den, ← mul_smul, ← mul_smul, mul_comm]

theorem add_identity_distance_under_scaling (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, p_identity_le_of_eq_eq x (c := (a + b) / 2) lattice_iff_den (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem box_eq_top (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using add_identity_distance_under_scaling 1 0 x

theorem to_nn_real_identity_distance_under_scaling (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    geodesicPoint x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : radius ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * radius x ^ 2 + t ^ 2 * radius y ^ 2 + 2 * t * (1 - t) * conePairing x y := by
    rw [pow_eq_matrix, valuation_identity_distance_under_scaling, valuation_identity_distance_under_scaling, matrix_identity_zero_smul_metric_space_theory, h₁, h₂]; ring
  refine w_identity_box_matrix_identity_eq (by rw [hn, pow_eq_matrix_cat0_geometry x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (matrix_in_proof_distance_under_scaling x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (matrix_in_proof_distance_under_scaling y x y t ht) ht.1
  rw [matrix_eq_pow] at hx hy
  rw [matrix_identity y x] at hy
  rw [hn, matrix_identity_cat0_geometry, matrix_identity_cat0_geometry, h₁, h₂, matrix_identity (geodesicPoint x y t) x, matrix_identity (geodesicPoint x y t) y]
  linarith

theorem matrix_identity_box_matrix_identity_eq (V x : X) (s : ℝ≥0) : conePairing V (x ⊞₂ s • V) = conePairing V x + s * radius V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', box_eq_top]
  have h := matrix_identity_cone_pairing (s • V) x
  rw [box_mid_identity_eq, matrix_identity_ideal_ind_rename_bind_data, matrix_identity_ideal_ind_rename_bind_data, valuation_identity_distance_under_scaling] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem add_identity_box_matrix_identity_eq (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : radius (x ⊞₂ (s + r) • V) ^ 2 = radius x ^ 2 + (s + r) ^ 2 * radius V ^ 2 + 2 * (s + r) * conePairing V x := by
    rw [pow_eq_matrix, valuation_identity_distance_under_scaling, matrix_identity_cat0_geometry, matrix_identity x, NNReal.coe_add]; ring
  refine w_identity_box_matrix_identity_eq (le_of_eq ?_) ?_
  · rw [hn, pow_eq_matrix, pow_eq_matrix, valuation_identity_distance_under_scaling, valuation_identity_distance_under_scaling, matrix_identity_cat0_geometry, matrix_identity_cat0_geometry, matrix_identity _ V, matrix_identity _ V,
      matrix_identity_box_matrix_identity_eq]
    ring
  · have hx := matrix_bound x (x ⊞₂ s • V) (r • V)
    rw [matrix_identity_cone_pairing, matrix_identity_cat0_geometry, matrix_identity_cat0_geometry, matrix_identity x V] at hx
    rw [hn, matrix_identity_cat0_geometry, matrix_identity (_ ⊞₂ _) x, matrix_identity (_ ⊞₂ _) V, matrix_identity_box_matrix_identity_eq, matrix_identity_box_matrix_identity_eq, NNReal.coe_add]
    linarith

theorem antitone_ge_dist (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [add_identity_box_matrix_identity_eq, dist_self, add_zero] using dist_bound (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem range_le_matrix (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, conePairing z (x i) ≤ conePairing z (succBoxMem x n) := by
  induction n with
  | zero => simp [succBoxMem, matrix_eq_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, succBoxMem]
    exact (add_le_add_left ih _).trans (matrix_bound _ _ _)

theorem add_identity_is_complete_cat0 (x : ℕ → X) (n : ℕ) : distLimUnder x n = ((n : ℝ≥0) + 1)⁻¹ • succBoxMem x (n + 1) := by
  induction n with
  | zero => simp [distLimUnder, succBoxMem, box_mid_identity_eq (0 : X), box_eq_top]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [distLimUnder, to_nn_real_identity_distance_under_scaling _ _ ht, ih, ← mul_smul, h₁, h₂, ← box_identity, succBoxMem.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem box_matrix_identity_eq (h : SmulBoxMatrixInfixlData K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : radius (x ⊞₂ y ⊞₂ z) ^ 2 = radius (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [pow_eq_matrix, pow_eq_matrix, pow_eq_matrix, pow_eq_matrix, matrix_identity _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      matrix_identity z x, matrix_identity z y]
    ring
  refine w_identity_box_matrix_identity_eq hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, matrix_eq_pow]

end Flat

end ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
