-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.PowEqMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem ioi_nonneg (x y : L2Filtration L) : 0 ≤ l2Dist x y := Real.sqrt_nonneg _

theorem sup_identity_iff_int_of_real_of_nonpos {x y : L2Filtration L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : integratedRelativeRank x y r = 0 := by
  simp only [integratedRelativeRank, fun a => rel_eq_zero (h a), integral_zero]

theorem value_eq_zero_strict_mono_gt_step (x : L2Filtration L) : l2Dist x x = 0 := by
  have zero : ∫ r in Ioi (0:ℝ), integratedRelativeRank x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    sup_identity_iff_int_of_real_of_nonpos fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using pow_eq_ioi x x

theorem add_bound_int_of_real_of_nonpos (x y z : L2Filtration L) (r r' : ℝ) : integratedRelativeRank x z (r + r') ≤ integratedRelativeRank x y r + integratedRelativeRank y z r' := by
  have shift : integratedRelativeRank y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integrable_gt_rel y z r').comp_sub_right r
  rw [shift, integratedRelativeRank, integratedRelativeRank, ← integral_add (integrable_gt_rel x y r) int]
  refine integral_mono (integrable_gt_rel x z _) ((integrable_gt_rel x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact rel_bound_trans _ _ _

theorem ioi_bound_int_of_real_of_nonpos (x y z : L2Filtration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), integratedRelativeRank x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), integratedRelativeRank x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), integratedRelativeRank y z r := by
  have int : ∀ (x y : L2Filtration L) {s : ℝ}, 0 < s → IntegrableOn (fun r => integratedRelativeRank x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (integratedRelativeRank x y) 0 hs).2 (by simpa using integrable_on_ioi x y)
  have scale : ∀ (x y : L2Filtration L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), integratedRelativeRank x y r = ∫ r in Ioi (0:ℝ), integratedRelativeRank x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (integratedRelativeRank x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (integrable_on_ioi x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := add_bound_int_of_real_of_nonpos x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem ioi_bound_l2_filtrations (x y z : L2Filtration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    l2Dist x z ^ 2 ≤ s⁻¹ * l2Dist x y ^ 2 + t⁻¹ * l2Dist y z ^ 2 := by
  have h₁ := ioi_bound_int_of_real_of_nonpos x y z hs ht h
  have h₂ := ioi_bound_int_of_real_of_nonpos z y x ht hs (by linarith)
  simp only [pow_eq_ioi]
  linarith

theorem add_bound_strict_mono_gt_step (x y z : L2Filtration L) : l2Dist x z ≤ l2Dist x y + l2Dist y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = l2Dist x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = l2Dist y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [ioi_nonneg x y]
  have b₀ : 0 < b := by linarith [ioi_nonneg y z]
  have le : l2Dist x z ^ 2 ≤ (a + b) ^ 2 :=
    calc l2Dist x z ^ 2 ≤ (a / (a + b))⁻¹ * l2Dist x y ^ 2 + (b / (a + b))⁻¹ * l2Dist y z ^ 2 :=
          ioi_bound_l2_filtrations x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact ioi_nonneg _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem measurable_gt_step_int_of_real_of_nonpos (x y : L2Filtration L) : Measurable fun a => rankDistance (x.step a) (y.step a) := by
  simpa only [rank_distance_eq_rel_add_rel, sub_zero] using (measurable_gt_rel x y 0).fun_add (measurable_gt_rel y x 0)

theorem e_nn_real_identity_int_of_real_of_nonpos (x y : L2Filtration L) :
    ∫⁻ a, ENNReal.ofReal (rankDistance (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂jointRankMeasure x y := by
  have h₁ := e_nn_real_identity_l2_filtrations x y 0
  have h₂ := e_nn_real_identity_l2_filtrations y x 0
  have m₁ := measurable_gt_rel x y 0
  rw [measure_identity_down x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [rank_distance_eq_rel_add_rel, fun a b => ENNReal.ofReal_add (rel_nonneg (L := L) a b) (rel_nonneg b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem integrable_gt_step_int_of_real_of_nonpos (x y : L2Filtration L) : Integrable fun a => rankDistance (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (integrable_gt_rel x y 0).add (integrable_gt_rel y x 0)
  simpa only [rank_distance_eq_rel_add_rel, sub_zero] using int

theorem step_eq_measure (x y : L2Filtration L) : ∫ a, rankDistance (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointRankMeasure x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => rank_distance_nonneg _ _) (integrable_gt_step_int_of_real_of_nonpos x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), e_nn_real_identity_int_of_real_of_nonpos]

theorem integral_le_real_int_of_real_of_nonpos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  have int := hf.integrable one_le_two
  have dist_bound_mul_mem_of_real : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * ∫ ω, f ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := fun t => by
    have expand : ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ =
        μ.real univ * (t * t) + (-2 * t) * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      have lin : Integrable (fun ω => t * t + (-2 * t) * f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg : 0 ≤ ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t - f ω)]
    linarith
  have := discrim_le_zero dist_bound_mul_mem_of_real
  rw [discrim] at this
  linarith

theorem integrable_le_dist (x y : L2Filtration L) : ∫ a, rankDistance (x.step a) (y.step a) ≤ √(totalRank L) * l2Dist x y := by
  have cs := integral_le_real_int_of_real_of_nonpos (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 (jointRankMeasure x y) from (mem_lp_gt_measure_pow_eq_measure x y).abs)
  simp only [sq_abs, ← pow_eq_measure, measure_identity_mem_lp_gt_measure] at cs
  rw [step_eq_measure]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (ioi_nonneg x y))).2
  rwa [mul_pow, Real.sq_sqrt CompleteRankLattice.ord_nonneg]

theorem x_eq_y_strict_mono_gt_step {x y : L2Filtration L} (h : l2Dist x y = 0) : x = y := by
  have zero : ∫ a, rankDistance (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using integrable_le_dist x y) (integral_nonneg fun a => rank_distance_nonneg _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => rank_distance_nonneg _ _) (integrable_gt_step_int_of_real_of_nonpos x y)] at zero
  exact x_eq_y_comp_step (Measure.dense_of_ae zero) fun a ha => eq_of_rel_add_rel_eq_zero ha

end ArithmeticProofFramework.IntegrableSqMeasureTheory
