-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_gt_tendsto_gt_matrix {β : Type*} [MeasurableSpace β] (χ : α → β) : Measurable fun a => χ (s a) :=
  fun t _ => by
    have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet

theorem integrable_gt_sub {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have measurableGtENNReal : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (measurable_gt_tendsto_gt_matrix anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne measurableGtENNReal.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain

namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

theorem deg_identity_deg_identity_top_identity_gt {deg : L → ℝ} {x : L2Filtration L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integratedDegree]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem LowStepFtopData.tail_le_enn_real {x : L2Filtration L} {R : ℝ} (hR : LowStepFtopData x R) (hRNonneg : 0 ≤ R) (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (integrable_gt_step_dist_le_measure hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring

theorem tendsto_gt_lam_tendsto_gt_matrix {ι : Type*} {l : Filter ι} {x : L2Filtration L} (hx : (range x.step).Finite) (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_hx_step hx
  have bound : Tendsto (fun i => 2 * (R : ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2 * (R : ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.tail_le_enn_real R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))

section shiftShiftIsCompl
variable {L' : Type*} [CompleteRankLattice L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L') (hvImpl : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_gt_matrix_private (S : L) {y : L2Filtration L} (hy : (range y.step).Finite) :
    Tendsto (fun i => conePairing (ofLatticeElement (f i S)) (mapRankPreserving (f i) (hvImpl i) (ht i) y) - conePairing (ofLatticeElement S) y) l (𝓝 0) := by
  refine (tendsto_gt_lam_tendsto_gt_matrix hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [bot_identity_comp_step (f i) (hvImpl i), CompleteRankLattice.val_bot]
  · simp [ht, hvImpl]
  · rw [step_identity_deg_identity_top_identity_gt, step_identity_deg_identity_top_identity_gt, ← integral_sub (integrable_gt_step _ _)
      (integrable_gt_step _ _)]
    simp only [step_identity_l2_filtrations, hvImpl, sub_sub_sub_cancel_right]

private theorem tendsto_gt_matrix_l2_filtration {x y : L2Filtration L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    Tendsto (fun i => conePairing (mapRankPreserving (f i) (hvImpl i) (ht i) x) (mapRankPreserving (f i) (hvImpl i) (ht i) y) - conePairing x y) l (𝓝 0) := by
  refine (tendsto_gt_lam_tendsto_gt_matrix hx (fun i S => conePairing (ofLatticeElement (f i S)) (mapRankPreserving (f i) (hvImpl i) (ht i) y) - conePairing (ofLatticeElement S) y)
    (fun i => ?_) (fun i => ?_) fun S => tendsto_gt_matrix_private f hvImpl ht lim S hy).congr fun i => ?_
  · simp [bot_identity_comp_step (f i) (hvImpl i), of_lattice_element_bot]
  · simp [ht, top_identity_deg_identity_top_identity_gt, measurable_snd_eq]
  · rw [integrable_eq_step, integrable_eq_step, ← integral_sub (integrable_gt_step_deg_identity_top_identity_gt _ _) (integrable_gt_step_deg_identity_top_identity_gt _ _)]
    simp only [step_identity_l2_filtrations, measurable_snd_eq, sub_sub_sub_cancel_right]

theorem tendsto_gt_matrix_tendsto_gt_matrix_saturated_families (x y : L2Filtration L) :
    Tendsto (fun i => conePairing (mapRankPreserving (f i) (hvImpl i) (ht i) x) (mapRankPreserving (f i) (hvImpl i) (ht i) y)) l (𝓝 (conePairing x y)) := by
  have add_monoid_algebra_eq_support : ∀ i z, radius (mapRankPreserving (f i) (hvImpl i) (ht i) z) = radius z := fun i z => (matrix_identity_finite_mass_systems _ _ _ z z).2
  have short : ∀ i z z', dist (mapRankPreserving (f i) (hvImpl i) (ht i) z) (mapRankPreserving (f i) (hvImpl i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (lipschitz_with_in_proof (f i) (hvImpl i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, derivationRatFuncTendstoGtMatrix⟩ := range_strict_bound x (ε := ε / 5 / (radius y + 1)) (by have := value_nonneg y; positivity)
  obtain ⟨y', -, hy', -, valueEqZeroTendstoGtMatrix⟩ := range_strict_bound y (ε := ε / 5 / (radius x' + 1)) (by have := value_nonneg x'; positivity)
  rw [lt_div_iff₀ (by have := value_nonneg y; positivity)] at derivationRatFuncTendstoGtMatrix
  rw [lt_div_iff₀ (by have := value_nonneg x'; positivity)] at valueEqZeroTendstoGtMatrix
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_gt_matrix_l2_filtration f hvImpl ht lim hx' hy') (ε / 5) (by positivity)]
    with i hi
  have h₁ := matrix_le_dist_distance_under_scaling y x x'
  have h₂ := matrix_le_dist_distance_under_scaling x' y y'
  have h₃ := (matrix_le_dist_distance_under_scaling (mapRankPreserving (f i) (hvImpl i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (value_nonneg _))
  have h₄ := (matrix_le_dist_distance_under_scaling (mapRankPreserving (f i) (hvImpl i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (value_nonneg _))
  rw [add_monoid_algebra_eq_support] at h₃ h₄
  rw [matrix_identity y, matrix_identity y] at h₁
  rw [matrix_identity (mapRankPreserving (f i) (hvImpl i) (ht i) y), matrix_identity (mapRankPreserving (f i) (hvImpl i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end shiftShiftIsCompl

end L2Filtration
end ArithmeticProofFramework
