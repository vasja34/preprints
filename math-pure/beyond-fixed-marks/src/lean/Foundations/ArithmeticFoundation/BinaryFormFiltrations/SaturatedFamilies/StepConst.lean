-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.MonoMonotoneTopValEqData
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem rangeStepStepConst.ioc_eq_step_step_const {L : Type*} [CompleteRankLattice L] {x : L2Filtration L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  have fin : ((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, is_open_mem_target⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.tendsto_gt_step a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a - l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e : val (x.step s) = val (x.step a) := by
    by_contra ne
    exact is_open_mem_target ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (RealValuedLattice.a_eq_b_directed_partial_sups (x.anti lt.le) e.le).symm

private theorem a_le_b_step_const {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  have lim : Tendsto (fun δ : ℝ => b + C * δ) (𝓝[>] 0) (𝓝 (b + C * 0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)

namespace SaturatedFiltration

def stepConstSaturatedFamilies (y : M.F) (hy : (Set.range y.step).Finite) : SaturatedFiltration M where
  step a := SaturatedFamily.const (y.step a)
  fin := (hy.image SaturatedFamily.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (SaturatedFamily.const_eq_zero _).1
  anti _ _ h _ := sub_top_unique_le fun _ => y.anti h
  left a := (rangeStepStepConst.ioc_eq_step_step_const hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (L2Filtration.step_in_proof_of_apply hy).low.imp fun _ => congrArg _
  high := (L2Filtration.step_in_proof_of_apply hy).high.imp fun _ => congrArg _

theorem step_const_eq_y (y : M.F) (hy) (p : K × K) : (stepConstSaturatedFamilies y hy).fiber p = y :=
  L2Filtration.ext (funext fun _ => SaturatedFamily.const_eq_s _ p)

theorem step_const_identity (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (stepConstSaturatedFamilies y hy).supportMemIdeal g hg q = subIntegralFinsetSumMeasureBotUnique fun _ => y :=
  L2Filtration.ext (funext fun _ => SaturatedFamily.const_identity _ hg q)

variable (c : SaturatedFiltration M)

theorem one_mul_sqrt_sq_eq {p : K × K} (hp : p ≠ 0) : radius (c.fiber p) = √(c.valEq c) := by
  rw [← one_mul (c.valEq c), (one_mul_gt hp).mul_eq_pow_mono_monotone_top_val_eq_data (x := c.fiber p) fun _ => rfl, Real.sqrt_sq (value_nonneg _)]

theorem matrix_le_dist_step_const (z z' : M.F) (s : OnePoint K) :
    conePairing z (c.fiber (homogeneousCoords s)) - conePairing z' (c.fiber (homogeneousCoords s)) ≤ √(c.valEq c) * dist z z' := by
  rw [matrix_identity z, matrix_identity z', ← c.one_mul_sqrt_sq_eq (value_ne_zero_support_monomial_eq s)]
  exact matrix_le_dist _ z z'

variable [Infinite K]

theorem tendsto_gt_matrix_saturated_families (y : M.F) (hy) : Tendsto (fun s : OnePoint K => conePairing y (c.fiber (homogeneousCoords s))) cofinite
    (𝓝 ((stepConstSaturatedFamilies y hy).valEq c)) := by
  simpa only [step_const_eq_y] using (stepConstSaturatedFamilies y hy).tendsto_gt_matrix_mono_monotone_top_val_eq_data c

theorem tendsto_gt_matrix_step_const (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => conePairing z (c.fiber (homogeneousCoords s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, is_open_mem_target⟩ := z.range_strict_bound_norm_le_pow (ε := ε / 4 / (√(c.valEq c) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at is_open_mem_target
  refine ⟨Metric.ball ((stepConstSaturatedFamilies y hy).valEq c) (ε / 2), ?_, fun u hu v hvImpl =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu hvImpl).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.tendsto_gt_matrix_saturated_families y hy) (ε / 4) (by positivity)] with s hs
  have h₁ := c.matrix_le_dist_step_const z y s
  have h₂ := c.matrix_le_dist_step_const y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]

theorem mul_le_matrix_step_const {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ conePairing (c.supportMemIdeal g hg q) (subIntegralFinsetSumMeasureBotUnique fun _ => z) := by
  refine a_le_b_step_const (C := q * √(c.valEq c) + radius (c.supportMemIdeal g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, is_open_mem_target⟩ := z.range_strict_bound_norm_le_pow hδ
  have h₁ : r - (stepConstSaturatedFamilies y hy).valEq c ≤ √(c.valEq c) * δ :=
    le_of_tendsto' (hr.sub (c.tendsto_gt_matrix_saturated_families y hy)) fun s =>
      (c.matrix_le_dist_step_const z y s).trans (mul_le_mul_of_nonneg_left is_open_mem_target.le (Real.sqrt_nonneg _))
  have h₂ := (const_identity_mul_identity_gt hg q).mul_le_matrix_mono_monotone_top_val_eq_data (c := stepConstSaturatedFamilies y hy) (c' := c) (x := (stepConstSaturatedFamilies y hy).supportMemIdeal g hg q)
    (y := c.supportMemIdeal g hg q) (fun _ => rfl) fun _ => rfl
  rw [step_const_identity, matrix_identity] at h₂
  have sum : dist (subIntegralFinsetSumMeasureBotUnique fun _ : Fin q => y) (subIntegralFinsetSumMeasureBotUnique fun _ => z) ≤ √q * δ := by
    rw [← Real.sqrt_sq dist_nonneg, dist_identity_saturated_families, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left is_open_mem_target.le (Real.sqrt_nonneg _)
  have h₃ := (matrix_le_dist (c.supportMemIdeal g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (value_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith

end SaturatedFiltration
end BinaryForms
end ArithmeticProofFramework
