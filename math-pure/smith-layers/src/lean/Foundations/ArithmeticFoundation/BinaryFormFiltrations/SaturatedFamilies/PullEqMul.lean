-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.NatAbsInlBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section PadicValIntPureTheory
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 limValueEqZero : SaturatedFamily M) (c c' : SaturatedFiltration M)
theorem dist_dist_identity_gt (z z' : M.F) (q : ℕ) : subSaturatedFamilies (z ⊞₂ z') q = subSaturatedFamilies z q ⊞₂ subIntegralFinsetSumMeasureBotUnique fun _ => z' := by
  simp only [subSaturatedFamilies, step_identity_sum_identity_gt, L2Filtration.nat_abs_identity_is_closed_membership]
theorem dist_identity_pull_eq_mul (z z' : M.F) (q : ℕ) : dist (subSaturatedFamilies z q) (subSaturatedFamilies z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_identity_integrable_on_lim, mul_pow, Real.sq_sqrt q.cast_nonneg]
theorem hp_step_eq (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    subSaturatedFamilies (geodesicPoint z z' t) q = geodesicPoint (subSaturatedFamilies z q) (subSaturatedFamilies z' q) t := by
  simp only [subSaturatedFamilies, sub_le_sub_iff_gt _ _ ht, lipschitz_dist_eq_eq (L2Filtration.isometry_gt_nat_abs _) z z' ht]
theorem SaturatedFiltration.step_hp_eq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.fiber p).rankMeasure = (c.fiber p').rankMeasure :=
  L2Filtration.measure_ext_of_ici_eq _ fun a => (L2Filtration.rank_measure_ici_eq_val_step _ a).trans (((c.step a).tendsto_nhds_unique_eq hp').trans ((c.step a).tendsto_nhds_unique_eq hp).symm)
theorem SaturatedFiltration.value_nonneg_sat_tendsto_at_top_ci_sup : 0 ≤ c.ringHomEqSupport := integral_nonneg fun a => (c.step a).value_nonneg_sat_tendsto_at_top_ci_sup
include hg
theorem SaturatedFamily.tendsto_gt_matrix_pull_eq_mul (z : M.F) : Tendsto (fun q : ℕ => (conePairing (subSaturatedFamilies z q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) -
    conePairing (subSaturatedFamilies (0 : M.F) q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q))) / q) atTop (𝓝 (𝔟.isIntegralToSubring g z)) := 𝔟.tendsto_gt_matrix_tendsto hg z
theorem SaturatedFiltration.tendsto_gt_matrix_pull_eq_mul (z : M.F) : Tendsto (fun q : ℕ => (conePairing (subSaturatedFamilies z q) (c.supportMemIdeal g hg q) -
    conePairing (subSaturatedFamilies (0 : M.F) q) (c.supportMemIdeal g hg q)) / q) atTop (𝓝 (c.isIntegralToSubring g z)) := by
  simpa only [(c.integrable_eq_step_integrable_on_lim hg z _).2, integral_div] using c.tendsto_gt_step_nat_abs_inl_bound hg z
theorem SaturatedFamily.nat_abs_inl_bound_eq {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : 𝔟.isIntegralToSubring g z = 𝔟.matrixLimUnder g z R :=
  𝔟.step_identity_interval_integral_eq hg hz
theorem SaturatedFiltration.nat_abs_inl_bound_eq {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : c.isIntegralToSubring g z = c.matrixLimUnder g z R := by
  simp only [SaturatedFiltration.isIntegralToSubring, SaturatedFiltration.matrixLimUnder, SaturatedFamily.nat_abs_inl_bound_eq hg _ hz]
theorem SaturatedFamily.nat_abs_identity_pull_eq_mul (z : M.F) :
    𝔟.isIntegralToSubring g z = ∫ θ in (0 : ℝ)..1, 𝔟.isIntegralToSubring g ((z.shift θ).discretize 1 0 one_pos) := 𝔟.integral_identity_nat_abs_inl_bound hg z
theorem SaturatedFamily.is_constructible_mem_as_ideal : 𝔟.isIntegralToSubring g 0 = 0 := 𝔟.value_eq_zero_nat_abs_inl_bound hg
theorem SaturatedFamily.nat_abs_eq_add_pull_eq_mul (z : M.F) (a : ℝ) : 𝔟.isIntegralToSubring g (z.shift a) = 𝔟.isIntegralToSubring g z + a * 𝔟.rank :=
  𝔟.add_identity_monotone_le_top_le hg hg (𝔟.matrix_identity_monotone_le_top_le_saturated_families hg z a)
theorem SaturatedFamily.const_eq_matrix_pull_eq_mul (S : M.Sub Unit) (z : M.F) : (SaturatedFamily.const S).isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement S) z := by
  have := (SaturatedFamily.const S).add_identity_monotone_le_top_le hg hg (z := 0) (z' := z) (m := conePairing (L2Filtration.ofLatticeElement S) z) fun q => by
    rw [SaturatedFamily.const_eq_matrix_monotone_le_top_le hg, SaturatedFamily.matrix_eq_zero_integrable_on_lim, zero_add]
  rwa [SaturatedFamily.is_constructible_mem_as_ideal hg, zero_add] at this
theorem SaturatedFamily.step_le_of_tendsto_of_tendsto_le {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.isIntegralToSubring g z ≤ 𝔟.isIntegralToSubring g z' :=
  𝔟.le_of_tendsto_of_tendsto_div_le_div_of_le hg h
theorem SaturatedFamily.sub_bound_pull_eq_mul (hConstBound : limValueEqZero ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.isIntegralToSubring g z - limValueEqZero.isIntegralToSubring g z ≤ 𝔟.isIntegralToSubring g z' - limValueEqZero.isIntegralToSubring g z' := by
  have := le_of_tendsto_of_tendsto' ((limValueEqZero.tendsto_gt_matrix_tendsto hg z').sub (limValueEqZero.tendsto_gt_matrix_tendsto hg z))
    ((𝔟.tendsto_gt_matrix_tendsto hg z').sub (𝔟.tendsto_gt_matrix_tendsto hg z)) fun q => by
      simpa only [← sub_div] using div_le_div_of_nonneg_right (𝔟.matrix_bound_monotone_le_top_le limValueEqZero hConstBound h q) q.cast_nonneg
  linarith
theorem SaturatedFamily.add_identity_hg_eq {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.isIntegralToSubring g' z = 𝔟.isIntegralToSubring g z := by
  simpa using 𝔟.add_identity_monotone_le_top_le hg hg' (m := 0) fun q => by rw [𝔟.matrix_identity_monotone_le_top_le hg hg' h, zero_mul, add_zero]
theorem SaturatedFamily.matrix_identity_pull_eq_mul {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z := by
  have rk : FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g)) = 𝔟.rank := 𝔟.tendsto_nhds_unique_eq fun h => hg (by
    rw [onePointMatrix, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have mvPolynomialPolynomialInrBoundBound := 𝔟.matrix_identity_nat_abs_inl_bound hg (z := z.shift (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.nat_abs_eq_add_pull_eq_mul hg, L2Filtration.matrix_identity_bounded_step_filtrations, L2Filtration.matrix_identity_eq, FiniteMassSubmoduleSystem.sub_card_eq, rk] at mvPolynomialPolynomialInrBoundBound
  exact add_right_cancel mvPolynomialPolynomialInrBoundBound

theorem SaturatedFamily.algebra_map_identity_pull_eq_mul (γ : GL (Fin 2) K) (z : M.F) : (𝔟.algebra_map_saturated_family γ).isIntegralToSubring (g * γ) z = 𝔟.isIntegralToSubring g z := by
  simp only [SaturatedFamily.isIntegralToSubring, SaturatedFamily.algebra_map_identity_saturated_families]
theorem SaturatedFamily.monotone_zero_le_one_eq {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (z : M.F) :
    (𝔟.hom φ).isIntegralToSubring g (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) = 𝔟.isIntegralToSubring g z := by
  simpa using 𝔟.add_identity_monotone_le_top_le hg hg (m := 0) fun q => by rw [𝔟.app_matrix_monotone_le_top_le φ hφ, zero_mul, add_zero]
omit hg in
theorem SaturatedFamily.pull_eq_mul (Λ : Frobenius K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).isIntegralToSubring (toZeroMatrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.isIntegralToSubring (toZeroMatrix (Λ.up 1 s)) z := by
  have det : ∀ v : OnePoint K, (toZeroMatrix v).det ≠ 0 := fun v => by rw [matrix_eq_one_support_monomial_eq]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_gt_matrix_tendsto (det s) _).comp (tendsto_id.const_mul_atTop' Λ.q_pos))
    (((𝔟.tendsto_gt_matrix_tendsto (det _) z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, 𝔟.pull_eq_matrix, Nat.cast_mul, mul_div_mul_left _ _ hq, mul_div_assoc]
end PadicValIntPureTheory
end BinaryForms
end ArithmeticProofFramework
