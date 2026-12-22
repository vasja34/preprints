-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.LinearMapMulLeft
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace submoduleExpandCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem sum_identity_integral_finset_sum_measure_bot_unique {J : Type} [Fintype J] (x : J → M.F) : (subIntegralFinsetSumMeasureBotUnique x).firstMoment = ∑ j, (x j).firstMoment := by
  have one : subIntegralFinsetSumMeasureBotUnique (fun _ : J => (L2Filtration.const 1 : M.F)) = L2Filtration.const 1 := L2Filtration.ext (funext fun a => by
    change piSubspace (fun _ => (L2Filtration.const 1 : M.F).step a) = _
    simp only [L2Filtration.const_eq_bot]
    split_ifs
    exacts [sub_eq_top, sub_eq_bot_integral_finset_sum_measure_bot_unique])
  simpa only [one, L2Filtration.matrix_eq_mul, one_mul] using matrix_identity_integral_finset_sum_measure_bot_unique (fun _ => L2Filtration.const 1) x

theorem sub_eq_mul_dist_bound (q : ℕ) : totalRank (M.Sub (Fin q)) = q * M.mass :=
  (FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem add_identity_dist_bound (z : M.F) (q : ℕ) : (subSaturatedFamilies z q).firstMoment = (subSaturatedFamilies (0 : M.F) q).firstMoment + q * z.firstMoment := by
  simp only [subSaturatedFamilies, sum_identity_integral_finset_sum_measure_bot_unique, L2Filtration.nat_abs_eq_add, L2Filtration.value_eq_zero_matrix_identity, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem step_identity_integrable_on_lim (z : M.F) (q : ℕ) (a : ℝ) : (subSaturatedFamilies z q).step a = piSubspace fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem nat_abs_identity_dist_bound (z : M.F) (c : ℝ) (q : ℕ) : subSaturatedFamilies (z.shift c) q = (subSaturatedFamilies z q).shift c :=
  L2Filtration.ext (funext fun a => by simp only [step_identity_integrable_on_lim, L2Filtration.nat_abs_eq_step, sub_right_comm])

theorem nat_abs_identity_local_conditions_at_points {L : Type*} [CompleteRankLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (c : ℝ) :
    t • x.shift c = (t • x).shift (t * c) := L2Filtration.ext (funext fun a => by
  rw [L2Filtration.nat_abs_eq_step, L2Filtration.step_bound_in_proof ht, L2Filtration.step_bound_in_proof ht, L2Filtration.nat_abs_eq_step, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem mul_identity_dist_bound (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.supportMemIdeal g hg q).firstMoment = q * (c.fiber p).firstMoment := by
  rw [L2Filtration.step_identity_sq_eq_sq_value_nonneg_le, L2Filtration.step_identity_sq_eq_sq_value_nonneg_le, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.supportMemIdeal g hg q).step a) = q * (c.step a).rank := (c.step a).mul_identity_pull_eq_fam hg q
  have h₂ : val ((c.fiber p).step a) = (c.step a).rank := (c.step a).tendsto_nhds_unique_eq hp
  simp only [h₁, h₂, sub_eq_mul_dist_bound, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem add_membership_dist_bound (𝔟 : SaturatedFamily M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.supportMemIdeal g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.supportMemIdeal g m).1 := by
  rw [← 𝔟.comap_submodule_identity_pull_eq_fam hg m n, SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action]
  convert hy using 1
  funext r
  simp only [arithmetic_action_eq_sum, polyMulMatrix, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : Data M k) (hk : 2 ≤ k) (hoff : D.SubalgebraMvPolynomial (onePointMatrix g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem inv_ne_zero_low_eq (q : ℕ) : subSaturatedFamilies (0 : M.F) q ⊞₂ ξ⁻¹ • D.saturatedFiltration.supportMemIdeal g hg q = subSaturatedFamilies (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) q := by
  refine L2Filtration.z_identity_sq_eq_sq_value_nonneg_le (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [L2Filtration.step_bound_in_proof (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (iff_equiv_identity (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [L2Filtration.step_eq_bot, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (iff_equiv_identity (fun i : Fin q => (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := step_bound_in_proof_data D hk hg hoff _ m (add_membership_dist_bound hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (iff_equiv_identity _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [L2Filtration.step_bound_in_proof (inv_ne_zero h0)]
    refine (D.saturatedFiltration.fiber (onePointMatrix g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [add_identity_dist_bound, L2Filtration.mul_identity_matrix_identity, L2Filtration.mul_identity_matrix_identity, mul_identity_dist_bound hg _ hoff.1, mul_left_comm]

theorem matrix_bound_local_conditions_at_points (q : ℕ) (y : L2Filtration (M.Sub (Fin q))) : conePairing (D.saturatedFiltration.supportMemIdeal g hg q) y / ξ ≤
    conePairing (subSaturatedFamilies (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) q) y - conePairing (subSaturatedFamilies (0 : M.F) q) y := by
  have := matrix_bound y (subSaturatedFamilies (0 : M.F) q) (ξ⁻¹ • D.saturatedFiltration.supportMemIdeal g hg q)
  rw [inv_ne_zero_low_eq hg D hk hoff hξ h0, matrix_identity_cat0_geometry, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [matrix_identity _ y]
  linarith

include hg in
theorem ge_of_tendsto_eventually_gt_at_top_le (c : SaturatedFiltration M) : D.saturatedFiltration.limUnderCofinite c / ξ ≤ c.isIntegralToSubring g (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) := by
  refine ge_of_tendsto (c.tendsto_gt_matrix_pull_eq_mul hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.saturatedFiltration.mul_le_matrix_lim_under_le_matrix hg c q) ξ.coe_nonneg).trans (matrix_bound_local_conditions_at_points hg D hk hoff hξ h0 q _)

include hg in
theorem dist_bound_local_conditions_at_points (hM : M.mass = 1) (z : M.F) :
    radius (D.saturatedFiltration.fiber (onePointMatrix g)).shiftByNegFirstMoment ^ 2 / ξ - dist z.shiftByNegFirstMoment (ξ⁻¹ • (D.saturatedFiltration.fiber (onePointMatrix g)).shiftByNegFirstMoment) * radius (D.saturatedFiltration.fiber (onePointMatrix g)).shiftByNegFirstMoment
      + z.firstMoment * (D.saturatedFiltration.fiber (onePointMatrix g)).firstMoment ≤ D.saturatedFiltration.isIntegralToSubring g z := by
  refine ge_of_tendsto (D.saturatedFiltration.tendsto_gt_matrix_pull_eq_mul hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := matrix_bound_local_conditions_at_points hg D hk hoff hξ h0 q ((D.saturatedFiltration.supportMemIdeal g hg q).shift (-(D.saturatedFiltration.fiber (onePointMatrix g)).firstMoment))
  have logDistBound := mul_identity_dist_bound hg D.saturatedFiltration hoff.1 q
  have oneLeMulOfOneLeOfOneLeDistBound := D.saturatedFiltration.pow_eq_mul_lim_under_le_matrix hg q
  rw [D.saturatedFiltration.pow_identity_lim_under_le_matrix hoff.1] at oneLeMulOfOneLeOfOneLeDistBound
  set h := D.saturatedFiltration.fiber (onePointMatrix g)
  set H := D.saturatedFiltration.supportMemIdeal g hg q
  have m0 : (H.shift (-h.firstMoment)).firstMoment = 0 := by rw [L2Filtration.nat_abs_eq_add, logDistBound, sub_eq_mul_dist_bound, hM]; ring
  have hMatrixEqPowDistBound : conePairing H (H.shift (-h.firstMoment)) = q * radius h.shiftByNegFirstMoment ^ 2 := by
    rw [L2Filtration.matrix_identity_bounded_step_filtrations, matrix_eq_pow, oneLeMulOfOneLeOfOneLeDistBound, logDistBound, L2Filtration.pow_identity_mid_le_dist (L := M.Sub Unit) hM]; ring
  have n0 : radius (H.shift (-h.firstMoment)) ^ 2 = q * radius h.shiftByNegFirstMoment ^ 2 := by
    rw [← matrix_eq_pow, L2Filtration.matrix_identity_real, m0, hMatrixEqPowDistBound, mul_zero, add_zero]
  have eval_bound_in_proof := matrix_le_dist (H.shift (-h.firstMoment)) (subSaturatedFamilies (ξ⁻¹ • h.shiftByNegFirstMoment) q) (subSaturatedFamilies z.shiftByNegFirstMoment q)
  have bound : radius (H.shift (-h.firstMoment)) * dist (subSaturatedFamilies (ξ⁻¹ • h.shiftByNegFirstMoment) q) (subSaturatedFamilies z.shiftByNegFirstMoment q) =
      q * (dist z.shiftByNegFirstMoment (ξ⁻¹ • h.shiftByNegFirstMoment) * radius h.shiftByNegFirstMoment) := by
    refine (sq_eq_sq₀ (mul_nonneg (value_nonneg _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (value_nonneg _)))).1 ?_
    rw [mul_pow, n0, dist_identity_pull_eq_mul, dist_comm]; ring
  have e₁ : conePairing (H.shift (-h.firstMoment)) (subSaturatedFamilies (ξ⁻¹ • h.shiftByNegFirstMoment) q) = conePairing (subSaturatedFamilies (ξ⁻¹ • h) q) (H.shift (-h.firstMoment)) := by
    rw [L2Filtration.shiftByNegFirstMoment, nat_abs_identity_local_conditions_at_points (inv_ne_zero h0), nat_abs_identity_dist_bound, L2Filtration.matrix_identity_bounded_step_filtrations, m0, mul_zero, add_zero,
      matrix_identity]
  have e₂ : conePairing (H.shift (-h.firstMoment)) (subSaturatedFamilies z.shiftByNegFirstMoment q) = conePairing (subSaturatedFamilies z q) H - h.firstMoment * (subSaturatedFamilies z q).firstMoment := by
    rw [L2Filtration.shiftByNegFirstMoment, nat_abs_identity_dist_bound, L2Filtration.matrix_identity_bounded_step_filtrations, m0, mul_zero, add_zero, L2Filtration.matrix_identity_real, matrix_identity]; ring
  rw [bound, e₁, e₂, add_identity_dist_bound] at eval_bound_in_proof
  rw [hMatrixEqPowDistBound, L2Filtration.matrix_identity_bounded_step_filtrations (subSaturatedFamilies 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end submoduleExpandCondition
end BinaryForms
end ArithmeticProofFramework
