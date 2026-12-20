-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.Isomorphic
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AemeasurableMeasurableFstTheory
universe u
open RadialMetricAction L2Filtration

section One
variable {L : Type*} [CompleteRankLattice L]

theorem integral_eq_measure (x : L2Filtration L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.rankMeasure = ∫ p, f p.1 ∂jointRankMeasure x x := by
  rw [← map_fst_joint_rank_measure x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem monotone_id_monotone_id_i_inf_congr : PrimesPminLogPminData id := ⟨monotone_id, 1, fun a => by simp⟩

theorem mul_gt_step_eq_indicator (t : ℝ≥0) : PrimesPminLogPminData fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem max_gt_tendsto_ge_at_top (A : ℝ≥0) : PrimesPminLogPminData fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem dist_eq_measure_monotone_id_i_inf_congr {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x y : L2Filtration L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂jointRankMeasure x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← monotone_id_eq_x monotone_id_monotone_id_i_inf_congr y]
  rw [dist_sq_eq_integral_sq_sub, measure_identity_step_eq_indicator, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_le_mul_monotone_id_i_inf_congr (x : L2Filtration L) (c d : ℝ) : dist (x.shift c) (x.shift d) ≤ |c - d| * √(totalRank L) :=
  dist_le_mul_tendsto_ge_at_top (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem pow_eq_matrix_monotone_id_i_inf_congr (x y : L2Filtration L) : radius (x ⊞₂ y) ^ 2 = conePairing (x ⊞₂ y) x + conePairing (x ⊞₂ y) y := by
  have h₁ := dist_identity_distance_under_scaling x y
  have h₂ := dist_identity_distance_under_scaling y x
  rw [box_mid_identity_eq y x] at h₂
  rw [conePairing, conePairing, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  {U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N} {x y : ∀ i, L2Filtration (L i)} {z w : L2Filtration N}

namespace StepIciData

theorem tendsto_gt_integral_monotone_id_i_inf_congr (hx : StepIciData U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).rankMeasure) 𝒰 (𝓝 (∫ a, f a ∂z.rankMeasure)) := by
  have hC0Impl : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [integral_eq_measure _ hf]
  exact hx.tendsto_gt_integral hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC0Impl)

theorem tendsto_gt_lim (hx : StepIciData U x z) (hy : StepIciData U y w) : Tendsto (fun i => conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing z w)) := by
  simp only [low_identity]
  refine hx.tendsto_gt_integral hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendsto_gt_lam (hx : StepIciData U x z) : Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius z)) := by
  simpa only [matrix_eq_pow, Real.sqrt_sq (value_nonneg _)] using (hx.tendsto_gt_lim hx).sqrt

theorem tendsto_gt_dist (hx : StepIciData U x z) (hy : StepIciData U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [matrix_eq_pow, ← integrable_on_eq_ioi, Real.sqrt_sq dist_nonneg] using
    (((hx.tendsto_gt_lim hx).add (hy.tendsto_gt_lim hy)).sub ((hx.tendsto_gt_lim hy).const_mul 2)).sqrt

theorem tendsto_gt_lim_mv_polynomial_iff_hyperfilter (hx : StepIciData U x z) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 z.firstMoment) :=
  hx.tendsto_gt_integral_monotone_id_i_inf_congr continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : StepIciData U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : StepIciData U y z :=
  ⟨hx.lamGt.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.cls_identity (h.mono fun i hi => by rw [hi])⟩

theorem z_x_condition_labelled_tensors (hx : FilterDistCondition 𝒰 x) (h : ∀ a, clsStep U x a = z.step a) : StepIciData U x z :=
  ⟨hx, fun a => by simp only [iioClsStep, h, ← z.left]⟩

theorem eval_bound_in_proof_monotone_id_i_inf_congr (hx : StepIciData U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : StepIciData U y z := by
  obtain ⟨w, hy⟩ := exists_int_measurable U (x := y) <| FilterDistCondition.root_filter fun ε hε =>
    ⟨x, hx.lamGt, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendsto_gt_dist hy) h)]

theorem adjoin_eq_top (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) (S : ∀ i, L i) : StepIciData U (fun i => ofLatticeElement (S i)) (ofLatticeElement (U.cls S)) := by
  refine z_x_condition_labelled_tensors (FilterDistCondition.low_le_rfl (R := 1) (.of_forall fun i => ⟨fun a ha => step_eq_top _ (by linarith),
    fun a ha => step_eq_bot_l2_filtrations _ ha⟩)) fun a => ?_
  simp only [clsStep, step_eq_bot_comp_step]
  split_ifs
  exacts [U.ideal_inclusion_eq_top, rfl, U.cls_eq_bot]

theorem const (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) (c : ℝ) : StepIciData U (fun _ => const c) (const c) := by
  refine z_x_condition_labelled_tensors (FilterDistCondition.low_le_rfl (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => const_eq_top_comp_step (ha.trans (neg_abs_le c)),
      fun a ha => const_eq_bot_comp_step ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [clsStep, const_eq_bot]
  split_ifs
  exacts [U.ideal_inclusion_eq_top, U.cls_eq_bot]

theorem box (hx : StepIciData U x z) (hy : StepIciData U y w) : StepIciData U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, hvImpl⟩ := exists_int_measurable U (hx.lamGt.box hy.lamGt)
  have norm : radius v ^ 2 = radius (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (hvImpl.tendsto_gt_lam.pow 2) ?_
    simp only [pow_eq_matrix]
    exact ((hx.tendsto_gt_lam.pow 2).add (hy.tendsto_gt_lam.pow 2)).add ((hx.tendsto_gt_lim hy).const_mul 2)
  have prod : radius v ^ 2 = conePairing v z + conePairing v w := by
    refine tendsto_nhds_unique (hvImpl.tendsto_gt_lam.pow 2) ?_
    simp only [pow_eq_matrix_monotone_id_i_inf_congr]
    exact (hvImpl.tendsto_gt_lim hx).add (hvImpl.tendsto_gt_lim hy)
  rwa [← w_identity ((sq_le_sq₀ (value_nonneg _) (value_nonneg _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : StepIciData U x z) {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (hc : Continuous φ) :
    StepIciData U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, hvImpl⟩ := exists_int_measurable U (hx.lamGt.comp h)
  obtain ⟨C, hC⟩ := h.rank_le_pow
  have lim := hx.tendsto_gt_integral hvImpl (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← dist_eq_measure_monotone_id_i_inf_congr h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem inl_condition_le_dist (hx : StepIciData U x z) (A : ℝ≥0) : StepIciData U (fun i => (x i).truncate A) (z.truncate A) := by
  simpa only [step_identity_le_max_left_eq A (max_gt_tendsto_ge_at_top A)] using hx.comp (max_gt_tendsto_ge_at_top A) (by fun_prop)

theorem smul (hx : StepIciData U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    StepIciData U (fun i => t i • x i) (τ • z) := by
  have fixed : StepIciData U (fun i => τ • x i) (τ • z) := by
    simpa only [max_min_eq τ (mul_gt_step_eq_indicator τ)] using hx.comp (mul_gt_step_eq_indicator τ) (by fun_prop)
  refine fixed.eval_bound_in_proof_monotone_id_i_inf_congr ?_
  simpa only [RadialMetricAction.dist_smul_smul_eq_abs_sub, sub_self, abs_zero, zero_mul, radius] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendsto_gt_lam

theorem nat_abs_in_proof (hx : StepIciData U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    StepIciData U (fun i => (x i).shift (c i)) (z.shift γ) := by
  have fixed : StepIciData U (fun i => (x i).shift γ) (z.shift γ) := by
    simpa only [const_eq_nat_abs] using hx.box (const U γ)
  refine fixed.eval_bound_in_proof_monotone_id_i_inf_congr (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_le_mul_monotone_id_i_inf_congr _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendsto_gt_lam_app_ultrafilter.sqrt

theorem isometry_of_dist_eq {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {N' : Type u} [CompleteRankLattice N'] (U' : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hvImpl : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : StepIciData U x z) : StepIciData U' (fun i => mapRankPreserving (f i) (hvImpl i) (ht i) (x i)) (mapRankPreserving F hV hT z) := by
  refine ⟨hx.lamGt.valuation_to_nn_real_coe (.of_forall fun i => step_identity_eq _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => clsStep U x b :=
    Antitone.directed_ge fun _ _ h => antitone_cls_step U x h
  rw [step_identity_l2_filtrations, hx.step, iioClsStep, iioClsStep, iInf_subtype', iInf_subtype',
    CompleteRankLattice.directed_semilattice_sup_eq F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem key_mv_polynomial {L₀ : Type*} [CompleteRankLattice L₀] (f : ∀ i, L₀ →o L i) (hvImpl : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : L2Filtration L₀) :
    StepIciData U (fun i => L2Filtration.mapRankPreserving (f i) (hvImpl i) (ht i) z) (L2Filtration.mapRankPreserving F hV hT z) :=
  z_x_condition_labelled_tensors (FilterDistCondition.box_lim_identity (.of_forall fun _ => step_identity_eq _ _ _ _)) fun _ => (hF _).symm

end StepIciData
end ArithmeticProofFramework.AemeasurableMeasurableFstTheory
