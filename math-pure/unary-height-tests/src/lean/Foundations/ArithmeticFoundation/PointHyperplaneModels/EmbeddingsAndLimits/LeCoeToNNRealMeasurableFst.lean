-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound
public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.BetweenIsFiniteMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AemeasurableMeasurableFstTheory
universe u
open RadialMetricAction L2Filtration

section One
variable {L : Type*} [CompleteRankLattice L]

theorem integrable_gt_norm_le_coe_to_nn_real_measurable_fst (x : L2Filtration L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.rankMeasure := by
  simpa only [Real.norm_eq_abs, sq_abs] using (mem_lp_in_proof x).integrable_sq

theorem dist_eq_eval (A : ℝ≥0) (x : L2Filtration L) : dist x (x.truncate A) ^ 2 = ∫ a, evalBetweenIsFiniteMeasure A a ∂x.rankMeasure := dist_eq_max A x

theorem mono_measurable_eq {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : (comp φ h x).rankMeasure = x.rankMeasure.map φ := by
  have hm := h.mono.measurable
  rw [rankMeasure, measure_identity_step_eq_indicator, ← map_fst_joint_rank_measure x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

theorem dist_bound_le_coe_to_nn_real_measurable_fst {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : L2Filtration L) : dist (comp φ h x) ((comp φ h x).truncate (K * (1 + A))) ≤ K * dist x (x.truncate A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, dist_eq_eval, dist_eq_eval, mono_measurable_eq,
    integral_map h.mono.measurable.aemeasurable (continuous_eval _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((integrable_eval (integrable_gt_norm_le_coe_to_nn_real_measurable_fst x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [evalBetweenIsFiniteMeasure, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

theorem const_iff_le_coe_to_nn_real_measurable_fst {x : L2Filtration L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : LowStepFtopData x R :=
  const_iff.2 ⟨h₁, h₂⟩

theorem sum_const_le_coe_to_nn_real_measurable_fst {x y : L2Filtration L} {R R' : ℝ} (hx : LowStepFtopData x R) (hy : LowStepFtopData y R') : LowStepFtopData (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : L2Filtration L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [const_eq_nat_abs, ← nat_abs_eq_const, nat_abs_identity, nat_abs_eq_const]
  refine const_iff_le_coe_to_nn_real_measurable_fst ?_ ?_
  · rw [neg_add, ← sum]; exact box_inclusion (const_iff.1 hx).1 (const_iff.1 hy).1
  · rw [← sum]; exact box_inclusion (const_iff.1 hx).2 (const_iff.1 hy).2

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {x y : ∀ i, L2Filtration (L i)}

def FilterDistCondition (𝒰 : Ultrafilter I) (x : ∀ i, L2Filtration (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε

namespace FilterDistCondition

theorem low_le_rfl {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), LowStepFtopData (x i) R) : FilterDistCondition 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).lam_identity_low_step_ftop_data_mono, dist_self]; exact hε.le⟩

theorem root_filter (h : ∀ ε > 0, ∃ y, FilterDistCondition 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : FilterDistCondition 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, is_open_mem_target⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (is_open_mem_target.and hA).mono fun i hi => ?_⟩
  linarith [dist_bound_matrix_bound (x := x i) (low_ite_eq_left (y i) A), dist_triangle (x i) (y i) ((y i).truncate A),
    hi.1, hi.2]

theorem congr (hx : FilterDistCondition 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : FilterDistCondition 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem valuation_to_nn_real_coe {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {x' : ∀ i, L2Filtration (L' i)} (hx : FilterDistCondition 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).rankMeasure = (x i).rankMeasure) : FilterDistCondition 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_eq_max, dist_eq_max, hi.2])) hi.1

theorem box_lim_identity {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).rankMeasure = μ) : FilterDistCondition 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (tendsto_ge_at_top (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_eq_max, dist_eq_max, hi, hj])

theorem polynomial_ne_num {ι : Type*} (s : Finset ι) {z : ι → ∀ i, L2Filtration (L i)} (h : ∀ k ∈ s, FilterDistCondition 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).truncate A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_bound_embeddings_and_limits (z k i) (Finset.le_sup (f := A) hk)]

theorem eval_eq_zero (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε := by
  obtain ⟨A, hA⟩ := polynomial_ne_num Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem comp (hx : FilterDistCondition 𝒰 x) {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) : FilterDistCondition 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.rank_le_pow
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (dist_bound_le_coe_to_nn_real_measurable_fst h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).truncate A)]

theorem box (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) : FilterDistCondition 𝒰 fun i => x i ⊞₂ y i := by
  refine root_filter fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.eval_eq_zero hy (half_pos hε)
  refine ⟨fun i => (x i).truncate A ⊞₂ (y i).truncate A, low_le_rfl (.of_forall fun i =>
    sum_const_le_coe_to_nn_real_measurable_fst (low_ite_eq_left _ A) (low_ite_eq_left _ A)), hA.mono fun i hi => (dist_bound _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end FilterDistCondition
end ArithmeticProofFramework.AemeasurableMeasurableFstTheory
