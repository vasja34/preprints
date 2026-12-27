-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.Trunc
public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem integral_identity_integrable_on_lim {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_gt_at_top_integrable_on_lim {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem exists_tendsto_at_top_integrable_on_lim {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, is_open_mem_target⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (is_open_mem_target q)
  have h₂ := abs_le.1 (is_open_mem_target N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem dist_identity_saturated_families (x y : J → M.F) : dist (subIntegralFinsetSumMeasureBotUnique x) (subIntegralFinsetSumMeasureBotUnique y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [integrable_on_eq_ioi, ← matrix_eq_pow, matrix_identity_integral_finset_sum_measure_bot_unique, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem step_exacts_gt (S : J → M.Sub Unit) : L2Filtration.ofLatticeElement (piSubspace S) = subIntegralFinsetSumMeasureBotUnique fun j => L2Filtration.ofLatticeElement (S j) := by
  ext1
  funext a
  change _ = piSubspace fun j => (L2Filtration.ofLatticeElement (S j)).step a
  simp only [L2Filtration.step_eq_bot_comp_step]
  split_ifs
  exacts [sub_eq_top.symm, rfl, sub_eq_bot_integral_finset_sum_measure_bot_unique.symm]
end

theorem step_identity_integrable_on_lim (z : M.F) (q : ℕ) (a : ℝ) : (subSaturatedFamilies z q).step a = piSubspace fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem dist_identity_integrable_on_lim (z z' : M.F) (q : ℕ) : dist (subSaturatedFamilies z q) (subSaturatedFamilies z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, subSaturatedFamilies, subSaturatedFamilies, dist_identity_saturated_families]
  simp [L2Filtration.dist_identity_matrix_identity]

theorem low_top_le_iff {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) : z.LowStepFtopData R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixIntegrableOnLim (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  conePairing (subSaturatedFamilies z q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) - conePairing (subSaturatedFamilies (0 : M.F) q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q))

def stepIntegrableOnLim (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.truncInProof g q fun i => z.step (a - i)

theorem integrable_gt_step_integrable_on_lim (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.stepIntegrableOnLim g q z a - 𝔟.stepIntegrableOnLim g q z' a := by
  have := (L2Filtration.integrable_gt_step (𝔟.supportMemIdeal g q) (subSaturatedFamilies z q)).sub
    (L2Filtration.integrable_gt_step (𝔟.supportMemIdeal g q) (subSaturatedFamilies z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem matrix_eq_step (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.matrixIntegrableOnLim g z q - 𝔟.matrixIntegrableOnLim g z' q = ∫ a, (𝔟.stepIntegrableOnLim g q z a - 𝔟.stepIntegrableOnLim g q z' a) := by
  rw [matrixIntegrableOnLim, matrixIntegrableOnLim, sub_sub_sub_cancel_right, matrix_identity, matrix_identity (subSaturatedFamilies z' q), L2Filtration.step_identity_deg_identity_top_identity_gt,
    L2Filtration.step_identity_deg_identity_top_identity_gt, ← integral_sub (L2Filtration.integrable_gt_step _ _) (L2Filtration.integrable_gt_step _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem matrix_eq_zero_integrable_on_lim (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.matrixIntegrableOnLim g 0 q = 0 := sub_self _

theorem integrable_eq_step_integrable_on_lim (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.matrixIntegrableOnLim g z q = ∫ a, (𝔟.stepIntegrableOnLim g q z a - 𝔟.stepIntegrableOnLim g q 0 a) := by
  rw [← matrix_eq_step, matrix_eq_zero_integrable_on_lim, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem step_identity_integrable_on_lim_low_step_ftop_data {z : M.F} {R : ℝ} (hz : z.LowStepFtopData R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.stepIntegrableOnLim g (q + n) z a = 𝔟.stepIntegrableOnLim g q z a + n * 𝔟.rank :=
  𝔟.add_identity_saturated_families hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem step_identity_integrable_on_lim_saturated_families {z : M.F} {R : ℝ} (hz : z.LowStepFtopData R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.stepIntegrableOnLim g (q + 1) z a = 𝔟.stepIntegrableOnLim g q z (a - 1) := by
  rw [stepIntegrableOnLim, 𝔟.add_identity_trunc hg (hz.high _ (by simpa using h)), stepIntegrableOnLim]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem step_eq_mul {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.stepIntegrableOnLim g (2 * R) 0 a = R * 𝔟.rank := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact L2Filtration.const_eq_bot_comp_step (by linarith [h.1])
  have top := 𝔟.add_identity_saturated_families hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => L2Filtration.const_eq_top_comp_step (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [value_eq_zero_trunc, zero_add, zero_add] at top
  rw [two_mul, stepIntegrableOnLim, 𝔟.add_identity_trunc_saturated_families hg R bot, top]

theorem matrix_identity_integrable_on_lim {z : M.F} {R : ℕ} (hz : z.LowStepFtopData R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrixIntegrableOnLim g z (q + 1) =
    𝔟.matrixIntegrableOnLim g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.stepIntegrableOnLim g (2 * R) z a - R * 𝔟.rank) := by
  have h0 : (0 : M.F).LowStepFtopData R := L2Filtration.anti_in_proof.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [integrable_eq_step_integrable_on_lim, integrable_eq_step_integrable_on_lim, integral_identity_integrable_on_lim (𝔟.integrable_gt_step_integrable_on_lim g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.step_identity_integrable_on_lim_low_step_ftop_data hg hz le, 𝔟.step_identity_integrable_on_lim_low_step_ftop_data hg h0 le, 𝔟.step_eq_mul hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.step_identity_integrable_on_lim_low_step_ftop_data hg hz le, 𝔟.step_identity_integrable_on_lim_low_step_ftop_data hg h0 le]
    ring
  · intro a ha
    rw [𝔟.step_identity_integrable_on_lim_saturated_families hg hz _ ha, 𝔟.step_identity_integrable_on_lim_saturated_families hg h0 _ ha]

theorem matrix_dist (z z' : M.F) (q : ℕ) :
    |𝔟.matrixIntegrableOnLim g z q / q - 𝔟.matrixIntegrableOnLim g z' q / q| ≤ √𝔟.rank * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := matrix_le_dist_distance_under_scaling (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) (subSaturatedFamilies z q) (subSaturatedFamilies z' q)
  rw [← Real.sqrt_sq (value_nonneg _), L2Filtration.pow_identity_matrix_identity, FiniteMassSubmoduleSystem.sub_card_eq, 𝔟.mul_identity_pull_eq_fam hg, dist_identity_integrable_on_lim,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', matrixIntegrableOnLim, matrixIntegrableOnLim, sub_sub_sub_cancel_right, matrix_identity,
    matrix_identity (subSaturatedFamilies z' q)]
  exact h

theorem tendsto_gt_matrix_integrable_on_lim {z : M.F} {R : ℕ} (hz : z.LowStepFtopData R) : Tendsto (fun q : ℕ => 𝔟.matrixIntegrableOnLim g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.stepIntegrableOnLim g (2 * R) z a - R * 𝔟.rank))) :=
  tendsto_gt_at_top_integrable_on_lim fun _ hq => 𝔟.matrix_identity_integrable_on_lim hg hz hq

theorem tendsto_gt_matrix_tendsto (z : M.F) : Tendsto (fun q : ℕ => 𝔟.matrixIntegrableOnLim g z q / q) atTop (𝓝 (𝔟.isIntegralToSubring g z)) := by
  refine tendsto_nhds_limUnder (exists_tendsto_at_top_integrable_on_lim fun ε hε => ?_)
  have lim := (L2Filtration.tendsto_gt_dist_low_step_ftop_data z).const_mul √𝔟.rank
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.tendsto_gt_matrix_integrable_on_lim hg (R := n) (L2Filtration.low_ite_eq_left z n),
    fun q => (𝔟.matrix_dist hg _ _ q).trans hn.le⟩

theorem step_identity_saturated_families {z : M.F} {R : ℕ} (hz : z.LowStepFtopData R) :
    𝔟.isIntegralToSubring g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.stepIntegrableOnLim g (2 * R) z a - R * 𝔟.rank) :=
  tendsto_nhds_unique (𝔟.tendsto_gt_matrix_tendsto hg z) (𝔟.tendsto_gt_matrix_integrable_on_lim hg hz)

theorem sub_le_dist_integrable_on_lim (z z' : M.F) : |𝔟.isIntegralToSubring g z - 𝔟.isIntegralToSubring g z'| ≤ √𝔟.rank * dist z z' :=
  le_of_tendsto' ((𝔟.tendsto_gt_matrix_tendsto hg z).sub (𝔟.tendsto_gt_matrix_tendsto hg z')).abs (𝔟.matrix_dist hg z z')

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
