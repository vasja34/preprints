-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.LeCoeToNNRealMeasurableFst
public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.IioIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AemeasurableMeasurableFstTheory
universe u
open RadialMetricAction L2Filtration

section One
variable {L : Type*} [CompleteRankLattice L]

theorem norm_le_card_isomorphic (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem pow_le_norm (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem integrable_gt_norm_isomorphic (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (jointRankMeasure x y) :=
  ((mem_lp_gt_measure x y).integrable_sq.add (mem_lp_gt_measure_l2_filtrations x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (norm_le_card_isomorphic p))

theorem integral_le_dist (x y : L2Filtration L) (A : ℝ≥0) :
    ∫ p, evalBetweenIsFiniteMeasure A p ∂jointRankMeasure x y ≤ dist x (x.truncate A) ^ 2 + dist y (y.truncate A) ^ 2 := by
  have cont := continuous_eval (E := ℝ) A
  have revInProof := integrable_eval (integrable_gt_norm_le_coe_to_nn_real_measurable_fst x) A
  have hIntegrableEqInt := integrable_eval (integrable_gt_norm_le_coe_to_nn_real_measurable_fst y) A
  rw [dist_eq_eval, dist_eq_eval]
  rw [← map_fst_joint_rank_measure x y] at revInProof ⊢
  rw [← map_snd_joint_rank_measure x y] at hIntegrableEqInt ⊢
  have hCompMeasurableIdentity := revInProof.comp_measurable measurable_fst
  have hCompMeasurableIdentityIsomorphic := hIntegrableEqInt.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (integrable_eval (integrable_gt_norm_isomorphic x y) A) (hCompMeasurableIdentity.add hCompMeasurableIdentityIsomorphic) fun p => ?_).trans_eq
    (integral_add hCompMeasurableIdentity hCompMeasurableIdentityIsomorphic)
  simp only [evalBetweenIsFiniteMeasure, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) {x y : ∀ i, L2Filtration (L i)}

theorem FilterDistCondition.filter_bound_isomorphic (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, evalBetweenIsFiniteMeasure A p ∂jointRankMeasure (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.eval_eq_zero hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (integral_le_dist _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

def clsStep (x : ∀ i, L2Filtration (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def iioClsStep (x : ∀ i, L2Filtration (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, clsStep U x b

theorem antitone_cls_step (x : ∀ i, L2Filtration (L i)) : Antitone (clsStep U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem antitone_in_proof_isomorphic (x : ∀ i, L2Filtration (L i)) : Antitone (iioClsStep U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem cls_step_bound (x : ∀ i, L2Filtration (L i)) {a b : ℝ} (h : b < a) : iioClsStep U x a ≤ clsStep U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem tendsto_gt_real_isomorphic (x y : ∀ i, L2Filtration (L i)) (a b : ℝ) :
    Tendsto (fun i => (jointRankMeasure (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (clsStep U x a ⊓ clsStep U y b))) := by
  simp only [joint_rank_measure_ici_prod_ici, clsStep, ← map_inf U.cls]
  exact U.tendsto_gt_at_top_tendsto _

theorem real_identity_isomorphic {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : ContinuousTendstoCondition (fun i => jointRankMeasure (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (iioClsStep U x a ⊓ iioClsStep U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have sFiniteInProof : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (clsStep U x a ⊓ clsStep U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (clsStep U x a' ⊓ clsStep U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.real_le_v (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendsto_gt_real_isomorphic U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendsto_gt_real_isomorphic U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := CompleteRankLattice.tendsto_gt_at_top_measured_systems (a := fun n : ℕ => clsStep U x (a - 1 / (n + 1)) ⊓ clsStep U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (antitone_cls_step U x (sFiniteInProof a hmn)) (antitone_cls_step U y (sFiniteInProof b hmn))
    rw [iInf_inf_eq, ← iio_eq_add (antitone_cls_step U x), ← iio_eq_add (antitone_cls_step U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (sFiniteInProof a hmn)) (Ici_subset_Ici.2 (sFiniteInProof b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (iio_eq_add (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (RealValuedLattice.strict_monotone_le (inf_le_inf (cls_step_bound U x h₂) (cls_step_bound U y h₄))).trans (step h₁ h₃).1

include U in
theorem is_finite_measure_gt_integrable (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    ContinuousTendstoCondition (fun i => jointRankMeasure (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.filter_bound_isomorphic hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂jointRankMeasure (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := integral_le_real_between_is_finite_measure (integrable_gt_norm_isomorphic (x i) (y i)) A
    rw [measure_identity_mem_lp_gt_measure] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := exists_measure_is_finite_measure 𝒰 (fun i => jointRankMeasure (x i) (y i)) (fun i => integrable_gt_norm_isomorphic _ _)
    (hC.mono fun i hi => (measure_identity_mem_lp_gt_measure _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.tail_le_enn_real (by fun_prop) (fun p => sq_nonneg _)
    (fun i => integrable_gt_norm_isomorphic _ _) hM).1⟩

theorem int_measurable (hx : FilterDistCondition 𝒰 x) : IsL2Filtration (iioClsStep U x) := by
  obtain ⟨γ, _, hγ, int⟩ := is_finite_measure_gt_integrable U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine antitone_anti (antitone_in_proof_isomorphic U x) (iio_identity_embeddings_and_limits _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (iioClsStep U x a), ← real_identity_isomorphic U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, measure_identity_mem_lp_gt_measure, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.tendsto_gt_lam_app_ultrafilter
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable_in_proof_between_is_finite_measure int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (pow_le_norm p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]

structure StepIciData (x : ∀ i, L2Filtration (L i)) (z : L2Filtration N) : Prop where
  lamGt : FilterDistCondition 𝒰 x
  step : ∀ a, z.step a = iioClsStep U x a

theorem exists_int_measurable (hx : FilterDistCondition 𝒰 x) : ∃ z, StepIciData U x z := ⟨.ofIsL2Filtration _ (int_measurable U hx), hx, fun _ => rfl⟩

variable {U} {z w : L2Filtration N}

theorem StepIciData.isomorphic_impl (h : StepIciData U x z) (h' : StepIciData U x w) : z = w :=
  L2Filtration.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem StepIciData.tendsto_gt_integral (hx : StepIciData U x z) (hy : StepIciData U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂jointRankMeasure (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂jointRankMeasure z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := is_finite_measure_gt_integrable U hx.lamGt hy.lamGt
  have hC0Impl : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [measure_identity z w fun a b => by rw [real_identity_isomorphic U hγ, hx.step, hy.step]]
  refine hγ.tendsto_gt_integral_between_is_finite_measure (fun i => integrable_gt_norm_isomorphic _ _) int (hx.lamGt.filter_bound_isomorphic hy.lamGt) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_norm p) hC0Impl]

end ArithmeticProofFramework.AemeasurableMeasurableFstTheory
