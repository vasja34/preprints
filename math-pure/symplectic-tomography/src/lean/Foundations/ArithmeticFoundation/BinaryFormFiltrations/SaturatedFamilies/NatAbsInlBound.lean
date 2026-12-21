-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.MonotoneLeTopLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

abbrev natAbsInlBound (z : M.F) (θ : ℝ) : M.F := (z.shift θ).discretize 1 0 one_pos

theorem step_identity_nat_abs_inl_bound (z : M.F) (θ a : ℝ) : (natAbsInlBound z θ).step a = z.step (⌈a⌉ - θ) := by simp

theorem low_le_rfl_nat_abs_inl_bound (z : M.F) (θ : ℝ) (n : ℕ) : IsIntegerStepWithin ((natAbsInlBound z θ).truncate n) n := by
  refine ⟨fun a => ?_, (L2Filtration.low_ite_eq_left _ n).low _ le_rfl, (L2Filtration.low_ite_eq_left _ n).high _ (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [L2Filtration.step_identity, step_identity_nat_abs_inl_bound, NNReal.coe_natCast, low, high, Int.ceil_intCast]

theorem step_bound_in_proof_nat_abs_inl_bound {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.truncate A).step a ≤ (z'.truncate A).step a := by
  simp only [L2Filtration.step_identity]
  split_ifs
  exacts [le_rfl, h a, le_rfl]

theorem add_bound_nat_abs_inl_bound (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    radius ((natAbsInlBound z θ).truncate n) ≤ √M.mass + (radius z + √M.mass) := by
  have clip := (L2Filtration.lipschitz_with_gt_lam (n : ℝ≥0)).dist_le_mul (natAbsInlBound z θ) 0
  rw [(L2Filtration.anti_in_proof.mono (NNReal.coe_nonneg _)).lam_identity_low_step_ftop_data_mono, NNReal.coe_one, one_mul] at clip
  have round := L2Filtration.dist_le_mul_is_closed_membership (θ := 0) one_pos (z.shift θ)
  rw [one_mul, dist_comm] at round
  have const : radius ((0 : M.F).shift θ) ≤ √M.mass := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [L2Filtration.nat_abs_eq_const]
    have := L2Filtration.pow_bound_in_proof_matrix_identity (x := (L2Filtration.const θ : M.F)) (R := 1)
      (L2Filtration.const_eq_top_comp_step (by linarith [hθ.1])) fun a ha => L2Filtration.const_eq_bot_comp_step (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.shift θ) ((0 : M.F).shift θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (L2Filtration.dist_identity_matrix_identity z 0 θ).le const))))

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem step_identity_interval_integral_eq {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : 𝔟.isIntegralToSubring g z = 𝔟.matrixLimUnder g z R := by
  rw [𝔟.step_identity_saturated_families hg (low_top_le_iff hz), intervalIntegral.integral_congr_ae (g := fun _ => 𝔟.matrixLimUnder g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step : ∀ i : ℕ, z.step (a - i) = z.step (R - i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [stepIntegrableOnLim, step]
  rfl

theorem le_of_tendsto_of_tendsto_div_le_div_of_le {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.isIntegralToSubring g z ≤ 𝔟.isIntegralToSubring g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_gt_matrix_tendsto hg z) (𝔟.tendsto_gt_matrix_tendsto hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.matrix_bound_step h q) q.cast_nonneg

theorem value_eq_zero_nat_abs_inl_bound : 𝔟.isIntegralToSubring g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_gt_matrix_tendsto hg 0) (by simp [matrix_eq_zero_integrable_on_lim])

theorem tendsto_gt_at_top_nat_abs_inl_bound (z : M.F) : Tendsto (fun n : ℕ => 𝔟.isIntegralToSubring g (z.truncate n)) atTop (𝓝 (𝔟.isIntegralToSubring g z)) := by
  have lim := (L2Filtration.tendsto_gt_dist_low_step_ftop_data z).const_mul √𝔟.rank
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.sub_le_dist_integrable_on_lim hg _ _

theorem integral_identity_saturated_families (z : M.F) (n : ℕ) :
    𝔟.isIntegralToSubring g (z.truncate n) = ∫ θ in (0 : ℝ)..1, 𝔟.isIntegralToSubring g ((natAbsInlBound z θ).truncate n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.stepIntegrableOnLim g (2 * n) (z.truncate n) a - n * 𝔟.rank) n
  rw [sub_zero] at flip
  rw [𝔟.step_identity_saturated_families hg (R := n) (L2Filtration.low_ite_eq_left z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt : θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.step_identity_interval_integral_eq hg (low_le_rfl_nat_abs_inl_bound z θ n), matrixLimUnder, stepIntegrableOnLim, truncInProof, mulEqPrime]
  congr 4
  funext i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
  have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [L2Filtration.step_identity, step_identity_nat_abs_inl_bound, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring

theorem integral_identity_nat_abs_inl_bound (z : M.F) : 𝔟.isIntegralToSubring g z = ∫ θ in (0 : ℝ)..1, 𝔟.isIntegralToSubring g (natAbsInlBound z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_gt_at_top_nat_abs_inl_bound hg z) ?_
  simp only [𝔟.integral_identity_saturated_families hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.rank * (√M.mass + (radius z + √M.mass))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_gt_at_top_nat_abs_inl_bound hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.le_of_tendsto_of_tendsto_div_le_div_of_le hg (step_bound_in_proof_nat_abs_inl_bound (fun a => ?_) _)).aestronglyMeasurable
    rw [step_identity_nat_abs_inl_bound, step_identity_nat_abs_inl_bound]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.sub_le_dist_integrable_on_lim hg ((natAbsInlBound z θ).truncate n) 0
    rw [𝔟.value_eq_zero_nat_abs_inl_bound hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (add_bound_nat_abs_inl_bound z hθ n) (Real.sqrt_nonneg _))

theorem matrix_identity_nat_abs_inl_bound {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z := by
  have hz : z.LowStepFtopData (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.step_identity_saturated_families hg hz, L2Filtration.step_identity_deg_identity_top_identity_gt, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [stepIntegrableOnLim, 𝔟.add_identity_unit hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.arithmetic_action_coord_eq hg,
      ite_eq_right ha.1.not_ge]
    simp [FiniteMassSubmoduleSystem.sub_card_eq]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, CompleteRankLattice.val_bot, sub_zero]

end SaturatedFamily

theorem SaturatedFiltration.integrable_eq_step_integrable_on_lim (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).matrixIntegrableOnLim g z q - if a ≤ 0 then z.firstMoment * q else 0) ∧
    conePairing (subSaturatedFamilies z q) (c.supportMemIdeal g hg q) - conePairing (subSaturatedFamilies (0 : M.F) q) (c.supportMemIdeal g hg q) =
      ∫ a, ((c.step a).matrixIntegrableOnLim g z q - if a ≤ 0 then z.firstMoment * q else 0) := by
  have mean : (subSaturatedFamilies z q).firstMoment - (subSaturatedFamilies (0 : M.F) q).firstMoment = z.firstMoment * q := by
    have := SaturatedFamily.const_eq_matrix_monotone_le_top_le hg ⊤ z q
    rw [SaturatedFamily.matrixIntegrableOnLim, SaturatedFamily.const_identity _ hg, sub_eq_top, matrix_identity, matrix_identity (subSaturatedFamilies 0 q)] at this
    simpa only [L2Filtration.top_eq_const, L2Filtration.matrix_eq_mul, one_mul] using this
  have e : ∀ a, ((c.step a).matrixIntegrableOnLim g z q - if a ≤ 0 then z.firstMoment * q else 0) =
      (conePairing (L2Filtration.ofLatticeElement ((c.supportMemIdeal g hg q).step a)) (subSaturatedFamilies z q) - if a ≤ 0 then (subSaturatedFamilies z q).firstMoment else 0) -
      (conePairing (L2Filtration.ofLatticeElement ((c.supportMemIdeal g hg q).step a)) (subSaturatedFamilies 0 q) - if a ≤ 0 then (subSaturatedFamilies (0 : M.F) q).firstMoment else 0) := by
    intro a
    rw [SaturatedFamily.matrixIntegrableOnLim, matrix_identity, matrix_identity (subSaturatedFamilies 0 q), ← mean]
    change _ = conePairing (L2Filtration.ofLatticeElement ((c.step a).supportMemIdeal g q)) _ - _ - (conePairing (L2Filtration.ofLatticeElement ((c.step a).supportMemIdeal g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(L2Filtration.integrable_gt_step_deg_identity_top_identity_gt _ _).sub (L2Filtration.integrable_gt_step_deg_identity_top_identity_gt _ _), ?_⟩
  rw [integral_sub (L2Filtration.integrable_gt_step_deg_identity_top_identity_gt _ _) (L2Filtration.integrable_gt_step_deg_identity_top_identity_gt _ _), ← L2Filtration.integrable_eq_step, ← L2Filtration.integrable_eq_step,
    matrix_identity, matrix_identity (subSaturatedFamilies 0 q)]

theorem SaturatedFiltration.tendsto_gt_step_nat_abs_inl_bound (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrixIntegrableOnLim g z q - if a ≤ 0 then z.firstMoment * q else 0) / q) atTop
      (𝓝 (c.isIntegralToSubring g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.isIntegralToSubring g z = ∫ a, ((c.step a).isIntegralToSubring g z - if a ≤ 0 then z.firstMoment else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).matrixIntegrableOnLim g z q - if a ≤ 0 then z.firstMoment * q else 0) / q =
      (c.step a).matrixIntegrableOnLim g z q / q - if a ≤ 0 then z.firstMoment else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.mass * radius z + |z.firstMoment|)
    (.of_forall fun q => ((c.integrable_eq_step_integrable_on_lim hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
    · have eval_bound_in_proof := (c.step a).matrix_dist hg z 0 q
      rw [SaturatedFamily.matrix_eq_zero_integrable_on_lim, zero_div, sub_zero] at eval_bound_in_proof
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (eval_bound_in_proof.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).monotone_le_top_le) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top : c.step a = SaturatedFamily.const ⊤ :=
        le_antisymm (fun e => le_top.trans (SaturatedFamily.const_eq_top e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, SaturatedFamily.const_eq_matrix_monotone_le_top_le hg, ite_eq_left h.2.le, L2Filtration.top_eq_const, L2Filtration.matrix_eq_mul, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot : c.step a = SaturatedFamily.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e => (SaturatedFamily.const_eq_bot_sat_tendsto_at_top_ci_sup e).le.trans bot_le
      rw [bot, SaturatedFamily.const_eq_matrix_monotone_le_top_le hg, ite_eq_right (by linarith [h.2]), L2Filtration.of_lattice_element_bot, matrix_eq_zero_distance_under_scaling, zero_mul, sub_self]
  · refine (((c.step a).tendsto_gt_matrix_tendsto hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm

end BinaryForms
end ArithmeticProofFramework
