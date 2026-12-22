-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.OfApply
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Measure

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : CardMonoCondition E E}
  (h : TagMatrixIccData r) {ρ : PreorderSubMonotoneTagData r} (W : AddMonoidAlgebraCondition ρ)
include h

theorem step_identity_measure_identity (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (existsLogCard h W (y • e)).step b = (existsLogCard h W e).step (b / y) := by
  rw [step_eq_read, step_eq_read, ← pow_identity_s_sup_bound ρ e hy, mul_div_cancel₀ b hy.ne']

theorem measure_identity_measure_identity_tagged_functional_realization (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    L2Filtration.jointRankMeasure (existsLogCard h W (s • ξ)) (existsLogCard h W (t • η)) =
      (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)).map fun p => (s * p.1, t * p.2) :=
  L2Filtration.measure_identity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step_identity_measure_identity h W ξ hs,
      step_identity_measure_identity h W η ht, ← L2Filtration.joint_rank_measure_ici_prod_ici]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, div_le_iff₀' hs, div_le_iff₀' ht]

theorem mul_identity_measure_identity (e : E) {y : ℝ} (hy : 0 < y) : (existsLogCard h W (y • e)).rankMeasure = (existsLogCard h W e).rankMeasure.map (y * ·) :=
  L2Filtration.measure_ext_of_ici_eq _ fun b => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, step_identity_measure_identity h W e hy, ← L2Filtration.rank_measure_ici_eq_val_step]
    congr 1
    ext x
    simp [div_le_iff₀' hy]

theorem tail_neg_real_gt (e : E) : (existsLogCard h W (-e)).rankMeasure = (existsLogCard h W e).rankMeasure.map fun x => -x := by
  have tail_neg : ∀ c, ((existsLogCard h W e).rankMeasure.map fun x => -x).real (Ici c) = (existsLogCard h W e).rankMeasure.real (Iic (-c)) :=
    fun c => by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp
  have lower : ∀ b, (existsLogCard h W e).rankMeasure.real (Iio b) = 1 - computableGtTail ρ e b := fun b => by
    rw [L2Filtration.real_eq_step_mem_lp_gt_measure, sub_eq_one_le_length_append_of_length_eq_zero h, step_eq_read, read_identity_le_length_append_of_length_eq_zero]
  refine measure_ext_of_ici_eq_measure (fun c c' hc => ?_) fun c c' hc => ?_
  · have := add_le_one_le_length_append_of_length_eq_zero h ρ e (neg_lt_neg hc)
    rw [neg_neg] at this
    rw [real_identity_le_length_append_of_length_eq_zero, tail_neg]
    exact le_trans (by rw [lower]; linarith) (measureReal_mono Iio_subset_Iic_self)
  · have := one_le_add h ρ e (-c)
    rw [neg_neg] at this
    rw [real_identity_le_length_append_of_length_eq_zero, tail_neg]
    exact (measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))).trans (by rw [lower]; linarith)

theorem e_nn_real_identity_measure_identity (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(existsLogCard h W e).rankMeasure = ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ (e : E) {t : ℝ}, 0 < t → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(existsLogCard h W e).rankMeasure =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := e_nn_real_identity_of_apply h W (t • e)
    rwa [mul_identity_measure_identity h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul, Real.norm_of_nonneg ht.le]
      at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (neg_pos.2 ht)
    rw [tail_neg_real_gt, lintegral_map (by fun_prop) (by fun_prop)] at this
    simpa using this
  · simp
  · exact pos e ht

theorem integrable_gt_exp (e : E) (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (existsLogCard h W e).rankMeasure :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (by rw [e_nn_real_identity_measure_identity]; exact ENNReal.ofReal_ne_top)

theorem exp_identity_measure_identity (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(existsLogCard h W e).rankMeasure = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    e_nn_real_identity_measure_identity, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem gaussian_real_identity_measure_identity (e : E) : (existsLogCard h W e).rankMeasure = (gaussianReal 0 1).map (‖e‖ * ·) := by
  refine Measure.map_id.symm.trans (all_integrable_exp_set_eq measurable_id (by fun_prop) (integrable_gt_exp h W e)
    (funext fun t => ?_))
  simp only [mgf, id, ← mul_assoc]
  rw [exp_identity_measure_identity, exp_identity_pair]

theorem value_eq_zero_measure_identity (e : E) : (existsLogCard h W e).firstMoment = 0 := by
  rw [L2Filtration.firstMoment, gaussian_real_identity_measure_identity, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal,
    mul_zero]

theorem step_eq_read_measure_identity (ξ η : E) (a b : ℝ) : (existsLogCard h W ξ).step a ⊓ (existsLogCard h W η).step b =
    W.read Unit (ρ.zMemRange ξ a ⟨0, 0⟩ ⊓ ρ.zMemRange η b ⟨0, 0⟩) :=
  (read_identity W (le_sup_right_le ρ _ _ _) (le_rfl_le ρ _ _ _) (le_sup_right_le ρ _ _ _) (le_rfl_le ρ _ _ _)).symm

theorem add_eq_measure (ξ η : E) :
    (existsLogCard h W (ξ + η)).rankMeasure = (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)).map fun p => p.1 + p.2 := by
  refine L2Filtration.add_identity_embeddings_and_limits (fun a b => ?_) (by simp [value_eq_zero_measure_identity])
  rw [step_eq_read_measure_identity, step_eq_read]
  exact (W.read Unit).mono (h.add_bound_z_mem_range ρ ξ η 0 a b)

theorem measure_eq_exp (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    expMeasure (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := exp_identity_measure_identity h W (s • ξ + t • η) 1
  rw [add_eq_measure, measure_identity_measure_identity_tagged_functional_realization h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa only [one_mul, expMeasure] using this

theorem measure_in_proof_measure_identity (ξ η : E) : IntegrableExpCondition (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)) := by
  refine mono_fun_prop (fun s => ?_) fun t => ?_
  · have := integrable_gt_exp h W ξ s
    rw [← L2Filtration.map_fst_joint_rank_measure _ (existsLogCard h W η)] at this
    exact this.comp_measurable measurable_fst
  · have := integrable_gt_exp h W η t
    rw [← L2Filtration.map_snd_joint_rank_measure (existsLogCard h W ξ)] at this
    exact this.comp_measurable measurable_snd

theorem measure_identity_tagged_functional_realization (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η) = measureTaggedFunctionalRealization p q s := by
  refine measure_ext_of_char_fun_dual_eq (measure_in_proof_measure_identity h W ξ η) (measure_in_proof_measure p q s) fun a ha b hb => ?_
  rw [measure_eq_exp h W ξ η ha hb, exp_identity_tagged_functional_realization, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, ← hp, ← hq, ← hs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  ring

end ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory
