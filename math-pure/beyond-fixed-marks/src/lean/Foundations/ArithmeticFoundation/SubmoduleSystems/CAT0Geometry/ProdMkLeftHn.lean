-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.DistanceUnderScaling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' x y z : X}
theorem matrix_identity_prod_mk_left_hn (h : n ⊞₂ n' = 0) : radius n' = radius n ∧ conePairing n n' = -radius n ^ 2 ∧ dist n n' = 2 * radius n := by
  have h₁ : radius n' = radius n := by rw [← dist_identity_distance_under_scaling n n', h, radius]
  have h₂ : conePairing n n' = -radius n ^ 2 := by
    have := pow_eq_matrix n n'
    rw [h, h₁, value_eq_zero_ideal_eq_log] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (value_nonneg n)) two_ne_zero, integrable_on_eq_ioi, h₁, h₂]
  ring
theorem value_eq_zero_radius (h : radius n' = radius n) (h' : conePairing n n' ≤ -radius n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : radius (n ⊞₂ n') ^ 2 ≤ 0 := by rw [pow_eq_matrix, h]; linarith
  exact iff_dist_eq_zero_dist_identity.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem value_eq_zero_prod_mk_left_hn (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← box_identity, h, value_eq_zero_distance_under_scaling]
theorem matrix_nonpos_prod_mk_left_hn (h : n ⊞₂ n' = 0) (z : X) : conePairing z n + conePairing z n' ≤ 0 := by simpa [h] using matrix_bound z n n'
theorem IdealIndRenameBindData.symm (h : IdealIndRenameBindData n n' z) : IdealIndRenameBindData n' n z := (add_comm _ _).trans h
theorem eval_iff_prod_mk_left_hn (n n' : X) : IdealIndRenameBindData n n' 0 := by simp [IdealIndRenameBindData]
theorem matrix_identity_smul (h : n ⊞₂ n' = 0) : IdealIndRenameBindData n n' n := by simp [IdealIndRenameBindData, matrix_eq_pow, (matrix_identity_prod_mk_left_hn h).2.1]
theorem IdealIndRenameBindData.smul (hz : IdealIndRenameBindData n n' z) (a : ℝ≥0) : IdealIndRenameBindData n n' (a • z) := by
  rw [IdealIndRenameBindData, matrix_identity_ideal_ind_rename_bind_data, matrix_identity_ideal_ind_rename_bind_data, ← mul_add, hz, mul_zero]
theorem IdealIndRenameBindData.step_condition (hz : IdealIndRenameBindData n n' z) (a : ℝ≥0) : IdealIndRenameBindData (a • n) (a • n') z := by
  rw [IdealIndRenameBindData, matrix_identity_cat0_geometry, matrix_identity_cat0_geometry, ← mul_add, hz, mul_zero]
theorem IdealIndRenameBindData.box (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) : IdealIndRenameBindData n n' (x ⊞₂ y) := by
  have h₁ := matrix_bound n x y
  have h₂ := matrix_bound n' x y
  rw [matrix_identity n, matrix_identity n, matrix_identity n] at h₁
  rw [matrix_identity n', matrix_identity n', matrix_identity n'] at h₂
  exact le_antisymm (matrix_nonpos_prod_mk_left_hn h _) (by linarith [hx.ge, hy.ge])
theorem is_closed_in_proof_prod_mk_left_hn (n n' : X) : IsClosed {z | IdealIndRenameBindData n n' z} :=
  isClosed_eq ((continuous_gt_matrix.comp (.prodMk_left n)).add (continuous_gt_matrix.comp (.prodMk_left n'))) continuous_const
theorem is_closed_proj_identity (h : n ⊞₂ n' = 0) : IsCompleteCAT0.IsClosedConvexNonempty {z | IdealIndRenameBindData n n' z} :=
  ⟨is_closed_in_proof_prod_mk_left_hn n n', proj_identity_distance_under_scaling (fun a _ hx => IdealIndRenameBindData.smul hx a) fun _ hx _ hy => IdealIndRenameBindData.box h hx hy, 0, eval_iff_prod_mk_left_hn n n'⟩
theorem IdealIndRenameBindData.matrix_identity_shift_is_compl (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) :
    conePairing n (x ⊞₂ y) = conePairing n x + conePairing n y := by
  have h₁ := matrix_bound n' x y
  have h₂ := matrix_nonpos_prod_mk_left_hn h (x ⊞₂ y)
  rw [matrix_identity n', matrix_identity n', matrix_identity n'] at h₁
  refine le_antisymm ?_ (matrix_bound n x y)
  rw [matrix_identity n, matrix_identity n, matrix_identity n]
  linarith [hx.ge, hy.ge]
theorem IdealIndRenameBindData.equiv_eq_zero (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := matrix_identity_prod_mk_left_hn h
  have h₁ : radius (x ⊞₂ n ⊞₂ n') ^ 2 = radius x ^ 2 := by
    rw [pow_eq_matrix, pow_eq_matrix, matrix_identity _ n', IdealIndRenameBindData.matrix_identity_shift_is_compl ((box_mid_identity_eq n' n).trans h) hx.symm (matrix_identity_smul h).symm,
      matrix_identity n', matrix_identity n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := matrix_bound x (x ⊞₂ n) n'
  have h₃ := matrix_bound x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [matrix_eq_pow] at h₃
    rw [integrable_on_eq_ioi, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem IdealIndRenameBindData.matrix_bound (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hz : IdealIndRenameBindData n n' z) :
    conePairing z (x ⊞₂ n) = conePairing z x + conePairing z n := by
  have h₁ := RadialMetricAction.matrix_bound z (x ⊞₂ n) n'
  rw [hx.equiv_eq_zero h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (RadialMetricAction.matrix_bound z x n)
theorem IdealIndRenameBindData.dist_bound (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := RadialMetricAction.dist_bound x n y n
  have h₂ := RadialMetricAction.dist_bound (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.equiv_eq_zero h, hy.equiv_eq_zero h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem IdealIndRenameBindData.elim_in_proof (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : radius (x ⊞₂ y ⊞₂ n) ^ 2 = radius (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [pow_eq_matrix, pow_eq_matrix, pow_eq_matrix, pow_eq_matrix, matrix_identity _ n, hx.matrix_identity_shift_is_compl h hy, hy.matrix_bound h hx,
      matrix_identity n, matrix_identity n]
    ring
  refine w_identity (le_of_sq_le_sq hn.le (value_nonneg _)) ?_
  have h₁ := RadialMetricAction.matrix_bound (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, conePairing z x + conePairing z y + conePairing z n ≤ conePairing (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [matrix_identity _ z]
    linarith [RadialMetricAction.matrix_bound z (x ⊞₂ y) n, RadialMetricAction.matrix_bound z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [matrix_eq_pow] at hx' hy' hn'
  rw [matrix_identity y x] at hy'
  rw [matrix_identity n x, matrix_identity n y] at hn'
  rw [pow_eq_matrix, pow_eq_matrix, hy.matrix_bound h hx]
  linarith
theorem IdealIndRenameBindData.add_identity_prod_mk_left_hn (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (matrix_identity_smul h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.step_condition b).elim_in_proof (value_eq_zero_prod_mk_left_hn h b) (ha.step_condition b), add_identity_distance_under_scaling]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).step_condition b).equiv_eq_zero (value_eq_zero_prod_mk_left_hn h b)]⟩
theorem matrix_identity_hn_eq {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : IdealIndRenameBindData n n' m) (h₂ : IdealIndRenameBindData n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, IdealIndRenameBindData n n' z → IdealIndRenameBindData m m' z → IdealIndRenameBindData (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (box_mid_identity_eq n' n).trans h
  obtain ⟨hn, hi, -⟩ := matrix_identity_prod_mk_left_hn h
  obtain ⟨hn', hi', -⟩ := matrix_identity_prod_mk_left_hn hm
  have h₃ : conePairing m n + conePairing m' n = 0 := by
    rw [matrix_identity m, matrix_identity m', ← h₁.matrix_identity_shift_is_compl h h₂, hm, matrix_eq_zero]
  have e₁ : conePairing m n + conePairing m n' = 0 := h₁
  have e₂ : conePairing m' n + conePairing m' n' = 0 := h₂
  have hsq : radius (m' ⊞₂ n') ^ 2 = radius (m ⊞₂ n) ^ 2 := by
    rw [pow_eq_matrix, pow_eq_matrix, hn, hn']
    linarith
  refine ⟨value_eq_zero_radius ((pow_left_inj₀ (value_nonneg _) (value_nonneg _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.matrix_bound h' (h₁.box h (matrix_identity_smul h)).symm, matrix_identity _ m', matrix_identity _ n', h₁.matrix_bound h h₂,
      h₁.symm.matrix_identity_shift_is_compl h' (matrix_identity_smul h).symm, pow_eq_matrix, matrix_identity m' m, matrix_identity n' m, matrix_identity n' n, hi, hi']
    linarith
  · rw [IdealIndRenameBindData, h₁.matrix_bound h hz, h₂.symm.matrix_bound h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end RadialMetricAction

end ArithmeticProofFramework
