-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.IntOfRealOfNonpos

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem e_nn_real_le_c {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (valuationLePow : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' valuationLePow.frequently

theorem e_nn_real_bound_tendsto_gt_at_top (x y : L2Filtration L) :
    ∫⁻ a, ENNReal.ofReal (rankDistance (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(totalRank L) * l2Dist x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gt_step_int_of_real_of_nonpos x y) (.of_forall fun a => rank_distance_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (integrable_le_dist x y)

theorem summable_gt_step_tendsto_gt_at_top {x y : ℕ → L2Filtration L} (h : Summable fun n => l2Dist (x n) (y n)) :
    ∀ᵐ a, Summable fun n => rankDistance ((x n).step a) ((y n).step a) := by
  have measurableGtENNReal : ∀ n, Measurable fun a => ENNReal.ofReal (rankDistance ((x n).step a) ((y n).step a)) := fun n =>
    (measurable_gt_step_int_of_real_of_nonpos _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (rankDistance ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurableGtENNReal n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => e_nn_real_bound_tendsto_gt_at_top (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (ioi_nonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum measurableGtENNReal) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (rank_distance_nonneg _ _)] using ENNReal.summable_toReal ha.ne

theorem strict_mono_gt_step {x : ℕ → L2Filtration L} {y : L2Filtration L} (h : Tendsto (fun n => l2Dist (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => rankDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => l2Dist (x (k n)) y :=
    .of_nonneg_of_le (fun n => ioi_nonneg _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (summable_gt_step_tendsto_gt_at_top (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem tendsto_gt_at_top_summable {s : ℕ → L} (h : Summable fun n => rankDistance (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => rankDistance (s n) b) atTop (𝓝 0) := by
  let := RealValuedLattice.metricSpaceInProof (L := L)
  have rangeBoundTendstoGtAtTop : CauchySeq s := cauchySeq_of_summable_dist h
  exact exists_lim_sig s (Metric.cauchySeq_iff.1 rangeBoundTendstoGtAtTop)

theorem antitone_eq_iio {u : ℕ → L2Filtration L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => rankDistance ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => rankDistance ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => rankDistance ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    x_le_y_directed_partial_sups (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have hAntitoneEqAnti : Antitone fun a => val (y a) := fun a b h => RealValuedLattice.strict_monotone_le (anti h)
    filter_upwards [h, hAntitoneEqAnti.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using RealValuedLattice.strict_monotone_le (below a ha b hb)
    exact a_eq_b_directed_partial_sups (above a ha) le ▸ hs a ha

theorem ioi_le_enn_real_l2_filtrations (x : L2Filtration L) : ∫⁻ t in Ioi (0:ℝ), x.rankMeasure {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.rankMeasure) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.rankMeasure (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (mem_lp_in_proof x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem ioi_le_enn_real (x : L2Filtration L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.rankMeasure) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (ioi_le_enn_real_l2_filtrations x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← rank_measure_ici_eq_val_step, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem ioi_le_enn_real_tendsto_gt_at_top (x : L2Filtration L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (totalRank L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.rankMeasure) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (ioi_le_enn_real_l2_filtrations x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← real_eq_step_mem_lp_gt_measure, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem tendsto_gt_at_top_tendsto {s : ℕ → L} {b : L} (h : Tendsto (fun n => rankDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => sub_bound _ _) h)

theorem c_eq_zero_tendsto_gt_at_top {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem antitone_measurable {u : ℕ → L2Filtration L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => rankDistance ((u n).step a) (y a)) atTop (𝓝 0)) (valuationLePow : ∀ n, ∫ s, s ^ 2 ∂(u n).rankMeasure ≤ B) :
    IsL2Filtration y := by
  have measurableGtENNReal : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => RealValuedLattice.strict_monotone_le (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun lamBinEntropy g₀ le => ⟨(measurable_id'.mul lamBinEntropy).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (measurableGtENNReal anti) (fun _ => CompleteRankLattice.padic_val_rat_nonneg _) <| e_nn_real_le_c
      (fun n => measurable_id'.mul (measurableGtENNReal (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_gt_at_top_tendsto ht).const_mul t))
      (.of_forall fun n => (ioi_le_enn_real (u n)).trans (ENNReal.ofReal_le_ofReal (valuationLePow n)))
  have neg : IntegrableOn (fun t => t * (totalRank L - val (y (-t)))) (Ioi 0) :=
    finite (((measurableGtENNReal anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (CompleteRankLattice.le_top_ord_nonneg_le _)) <|
      e_nn_real_le_c (fun n => measurable_id'.mul (((measurableGtENNReal (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendsto_gt_at_top_tendsto ht).const_sub _).const_mul t))
        (.of_forall fun n => (ioi_le_enn_real_tendsto_gt_at_top (u n)).trans (ENNReal.ofReal_le_ofReal (valuationLePow n)))
  refine ⟨anti, left, CompleteRankLattice.a_eq_top (sub_nonpos.1 (le_of_eq ?_)), CompleteRankLattice.a_eq_bot (le_of_eq ?_), pos, ?_⟩
  · exact c_eq_zero_tendsto_gt_at_top neg (sub_nonneg.2 (CompleteRankLattice.le_top_ord_nonneg_le _))
      fun t => sub_le_sub_left (RealValuedLattice.strict_monotone_le (le_iSup y _)) _
  · exact c_eq_zero_tendsto_gt_at_top pos (CompleteRankLattice.padic_val_rat_nonneg _) fun t => RealValuedLattice.strict_monotone_le (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem integral_bound_tendsto_gt_at_top (x y : L2Filtration L) : ∫ s, s ^ 2 ∂x.rankMeasure ≤ 2 * l2Dist x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.rankMeasure := by
  have i₁ := (mem_lp_gt_measure_pow_eq_measure x y).integrable_sq.const_mul 2
  have i₂ := (mem_lp_gt_measure_l2_filtrations x y).integrable_sq.const_mul 2
  rw [← map_fst_joint_rank_measure x y, ← map_snd_joint_rank_measure x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), pow_eq_measure, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (mem_lp_gt_measure x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem add_le_step (x y v : L2Filtration L) (r : ℝ) :
    integratedRelativeRank x y r + integratedRelativeRank y x r ≤ integratedRelativeRank x v r + integratedRelativeRank v x r + ∫ a, rankDistance (v.step a) (y.step a) := by
  have h₁ := add_bound_int_of_real_of_nonpos x v y r 0
  have h₂ := add_bound_int_of_real_of_nonpos y v x 0 r
  have h₃ := integral_add (integrable_gt_rel v y 0) (integrable_gt_rel y v 0)
  simp only [add_zero, zero_add, sub_zero, ← rank_distance_eq_rel_add_rel, integratedRelativeRank] at *
  linarith

theorem ioi_eq_enn_real_tendsto_gt_at_top (x y : L2Filtration L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (integratedRelativeRank x y r + integratedRelativeRank y x r) = ENNReal.ofReal (l2Dist x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => integratedRelativeRank x y r + integratedRelativeRank y x r) (Ioi 0) := (integrable_on_ioi x y).add (integrable_on_ioi y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (value_nonneg_det_gt_from_blocks _ _ _) (value_nonneg_det_gt_from_blocks _ _ _)),
    pow_eq_ioi, integral_add (integrable_on_ioi x y) (integrable_on_ioi y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem c_bound_tendsto_gt_at_top {x y : L2Filtration L} {v : ℕ → L2Filtration L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, rankDistance ((v n).step a) (y.step a)) atTop (𝓝 0))
    (valuationLePow : ∀ᶠ n in atTop, l2Dist x (v n) ≤ C) : l2Dist x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => integratedRelativeRank x (v n) r + integratedRelativeRank (v n) x r) atTop (𝓝 (integratedRelativeRank x y r + integratedRelativeRank y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := add_le_step x y (v n) r
    have h₂ := add_le_step x (v n) y r
    simp only [sup_comm_inf_comm_eq (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have eNNRealLeB := e_nn_real_le_c (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (antitone_in_proof_det_gt_from_blocks x (v n)).measurable.fun_add (antitone_in_proof_det_gt_from_blocks (v n) x).measurable) (.of_forall conv)
    (valuationLePow.mono fun n hn => by
      rw [ioi_eq_enn_real_tendsto_gt_at_top]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact ioi_nonneg _ _))
  rw [ioi_eq_enn_real_tendsto_gt_at_top, ENNReal.ofReal_le_ofReal_iff (by positivity)] at eNNRealLeB
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem tendsto_gt_step_step_rank_integrals (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => rankDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => rankDistance p (s n)) atTop (𝓝 (rankDistance p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := rel_triangle p (s n) b
  have h₂ := rel_triangle p b (s n)
  rw [sup_comm_inf_comm_eq b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem tendsto_gt_at_top_l2_filtrations (u : ℕ → L2Filtration L) (h : ∀ N n m, N ≤ n → N ≤ m → l2Dist (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => l2Dist (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => l2Dist (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => ioi_nonneg _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := antitone_eq_iio ((summable_gt_step_tendsto_gt_at_top sum).mono fun a => tendsto_gt_at_top_summable)
  have valuationLePow : ∀ n, ∫ s, s ^ 2 ∂(u n).rankMeasure ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).rankMeasure := fun n => by
    refine (integral_bound_tendsto_gt_at_top (u n) (u 0)).trans ?_
    gcongr
    exacts [ioi_nonneg _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : L2Filtration L := .ofIsL2Filtration s (antitone_measurable anti left lim valuationLePow)
  have is_open_mem_target : ∀ n, ∀ᶠ m in atTop, l2Dist (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have a_mem_intermediate_field : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, rankDistance ((u n).step a) (y.step a) ≤ √(totalRank L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_gt_step_int_of_real_of_nonpos _ y) (.of_forall fun a => rank_distance_nonneg _ _)]
    refine e_nn_real_le_c (fun m => measurable_gt_step_int_of_real_of_nonpos (u n) (u m)) (lim.mono fun a => tendsto_gt_step_step_rank_integrals _)
      ((is_open_mem_target n).mono fun m hm => (e_nn_real_bound_tendsto_gt_at_top _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, rankDistance ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => rank_distance_nonneg _ _) one (by simpa using a_mem_intermediate_field.const_mul √(totalRank L))
  exact ⟨y, squeeze_zero (fun n => ioi_nonneg _ _) (fun n => c_bound_tendsto_gt_at_top (by positivity) l1 (is_open_mem_target n)) a_mem_intermediate_field⟩

end ArithmeticProofFramework.IntegrableSqMeasureTheory
