-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.IsClosedMembership

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem measure_identity_matrix_identity (x y : L2Filtration L) (c : ℝ) :
    jointRankMeasure (x.shift c) y = (jointRankMeasure x y).map fun p => (p.1 + c, p.2) :=
  measure_identity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), nat_abs_eq_step, ← joint_rank_measure_ici_prod_ici]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem measurable_gt (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem measure_identity_bounded_step_filtrations (x y : L2Filtration L) (a : ℝ) :
    jointRankMeasure (ofLatticeElement (x.step a)) y = (jointRankMeasure x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  measure_identity _ _ fun c b => by
    rw [map_measureReal_apply ((measurable_gt a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [step_eq_top _ h₀, top_inf_eq, ← measure_eq_step_l2_filtrations x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [step_eq_s _ h₀ h₁, ← joint_rank_measure_ici_prod_ici]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [step_eq_bot_l2_filtrations _ h₁, bot_inf_eq, CompleteRankLattice.val_bot, ← measureReal_empty (μ := jointRankMeasure x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem measure_identity_first_moment (x y : L2Filtration L) : x.firstMoment = ∫ p, p.1 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_fst_joint_rank_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem measure_identity_model (x y : L2Filtration L) : y.firstMoment = ∫ p, p.2 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_snd_joint_rank_measure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_gt_prod_identity (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure x y) :=
  (mem_lp_gt_measure x y).integrable one_le_two
theorem integrable_gt_measure_matrix_identity (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.2) (jointRankMeasure x y) :=
  (mem_lp_gt_measure_l2_filtrations x y).integrable one_le_two
theorem integrable_gt_measure_bounded_step_filtrations (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointRankMeasure x y) :=
  (mem_lp_gt_measure x y).integrable_mul (mem_lp_gt_measure_l2_filtrations x y)

theorem matrix_identity_real (x y : L2Filtration L) (c : ℝ) : conePairing (x.shift c) y = conePairing x y + c * y.firstMoment := by
  rw [low_identity, low_identity, measure_identity_matrix_identity, integral_map (by fun_prop) (by fun_prop), measure_identity_model x y, ← integral_const_mul,
    ← integral_add (integrable_gt_measure_bounded_step_filtrations x y) ((integrable_gt_measure_matrix_identity x y).const_mul c)]
  simp only [add_mul]

theorem matrix_identity_bounded_step_filtrations (x y : L2Filtration L) (c : ℝ) : conePairing x (y.shift c) = conePairing x y + c * x.firstMoment := by
  rw [matrix_identity, matrix_identity_real, matrix_identity]

theorem nat_abs_eq_const (c : ℝ) : (0 : L2Filtration L).shift c = const c := by
  ext a; simp [step_eq_bot, const_eq_bot]

theorem matrix_eq_mul (c : ℝ) (y : L2Filtration L) : conePairing (const c) y = c * y.firstMoment := by
  rw [← nat_abs_eq_const, matrix_identity_real, matrix_eq_zero_distance_under_scaling, zero_add]

theorem nat_abs_eq_add (x : L2Filtration L) (c : ℝ) : (x.shift c).firstMoment = x.firstMoment + c * totalRank L := by
  rw [measure_identity_first_moment _ x, measure_identity_matrix_identity, integral_map (by fun_prop) (by fun_prop), measure_identity_first_moment x x,
    integral_add (integrable_gt_prod_identity x x) (integrable_const c), integral_const, measure_identity_mem_lp_gt_measure, smul_eq_mul, mul_comm]

theorem value_eq_zero_matrix_identity : (0 : L2Filtration L).firstMoment = 0 := by
  simpa [matrix_eq_zero] using (matrix_eq_mul (L := L) 1 0).symm

theorem card_eq_c (c : ℝ) : (const c : L2Filtration L).firstMoment = c * totalRank L := by
  rw [← nat_abs_eq_const, nat_abs_eq_add, value_eq_zero_matrix_identity, zero_add]

theorem mul_identity_matrix_identity (t : ℝ≥0) (x : L2Filtration L) : (t • x).firstMoment = t * x.firstMoment := by
  simpa [matrix_eq_mul] using matrix_identity_cat0_geometry t (const 1) x

theorem matrix_eq_measure_matrix_identity (x y : L2Filtration L) (a : ℝ) : conePairing (ofLatticeElement (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂jointRankMeasure x y := by
  rw [low_identity, measure_identity_bounded_step_filtrations, integral_map
    ((measurable_gt a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem step_eq_s_matrix_identity (S : L) : (ofLatticeElement S).step 1 = S := step_eq_s S one_pos le_rfl

theorem matrix_eq_step_matrix_identity (x y : L2Filtration L) (a b : ℝ) :
    conePairing (ofLatticeElement (x.step a)) (ofLatticeElement (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (measurable_gt a measurable_const measurable_const)
  have law : jointRankMeasure y (ofLatticeElement (x.step a)) = (jointRankMeasure x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [measure_identity_down, measure_identity_bounded_step_filtrations, Measure.map_map measurable_swap
      ((measurable_gt a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [matrix_identity, matrix_eq_measure_matrix_identity, law, integral_map hm.aemeasurable
    (measurable_gt b measurable_snd measurable_const).aestronglyMeasurable, ← joint_rank_measure_ici_prod_ici,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem matrix_identity_of_lattice_element (S T : L) : conePairing (ofLatticeElement S) (ofLatticeElement T) = val (S ⊓ T) := by
  simpa only [step_eq_s_matrix_identity] using matrix_eq_step_matrix_identity (ofLatticeElement S) (ofLatticeElement T) 1 1

theorem top_eq_const : ofLatticeElement (⊤ : L) = const 1 := by
  ext a; simp only [step_eq_bot_comp_step, const_eq_bot]; split_ifs with h h' <;> first | rfl | linarith

theorem of_lattice_element_bot : ofLatticeElement (⊥ : L) = 0 := by
  ext a; simp only [step_eq_bot_comp_step, step_eq_bot, ite_self]

theorem matrix_identity_eq (S : L) : (ofLatticeElement S).firstMoment = val S := by
  simpa [top_eq_const, matrix_eq_mul] using matrix_identity_of_lattice_element ⊤ S

theorem pow_identity_matrix_identity (S : L) : radius (ofLatticeElement S) ^ 2 = val S := by rw [← matrix_eq_pow, matrix_identity_of_lattice_element, inf_idem]

theorem pow_eq_integral (x : L2Filtration L) : radius x ^ 2 = ∫ a, a ^ 2 ∂x.rankMeasure := by
  have diag : jointRankMeasure x x = x.rankMeasure.map fun a => (a, a) := measure_identity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← rank_measure_ici_eq_val_step]
    congr 1
    ext p
    simp
  rw [← matrix_eq_pow, low_identity, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem step_identity_eq {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (x : L2Filtration L) : (mapRankPreserving f hvImpl ht x).rankMeasure = x.rankMeasure :=
  measure_ext_of_ici_eq _ fun a => by rw [rank_measure_ici_eq_val_step, step_identity_l2_filtrations, hvImpl]

theorem measurable_snd_eq {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (x : L2Filtration L) :
    (mapRankPreserving f hvImpl ht x).firstMoment = x.firstMoment := by rw [firstMoment, step_identity_eq, firstMoment]

theorem dist_identity_bounded_step_filtrations {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : L2Filtration L) : dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = dist x y := by
  simp only [dist_eq_ioi, integratedRelativeRank, RealValuedLattice.rel, step_identity_l2_filtrations, ← hi, hvImpl]

theorem dist_identity_matrix_identity (x y : L2Filtration L) (c : ℝ) : dist (x.shift c) (y.shift c) = dist x y := by
  have shift : ∀ (x y : L2Filtration L) r, integratedRelativeRank (x.shift c) (y.shift c) r = integratedRelativeRank x y r := fun x y r => by
    rw [integratedRelativeRank, integratedRelativeRank, ← integral_sub_right_eq_self (fun a => RealValuedLattice.rel (x.step a) (y.step (a - r))) c]
    simp only [nat_abs_eq_step, sub_right_comm]
  simp only [dist_eq_ioi, shift]

theorem a_mem_icc {x : L2Filtration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.rankMeasure, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.rankMeasure, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [real_eq_step_mem_lp_gt_measure, h₁, totalRank, sub_self]
  have high : ∀ᵐ a ∂x.rankMeasure, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.rankMeasure (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [rank_measure_ici_eq_val_step, h₂ _ hq, CompleteRankLattice.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem pow_bound_in_proof_matrix_identity {x : L2Filtration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    radius x ^ 2 ≤ R ^ 2 * totalRank L := by
  rw [pow_eq_integral, ← rank_measure_univ x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (mem_lp_in_proof x).integrable_sq (integrable_const _) ?_
  filter_upwards [a_mem_icc h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem integrable_gt_volume (x y : L2Filtration L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (jointRankMeasure x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (jointRankMeasure x y)) :=
    (integrable_gt_measure_matrix_identity x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem interval_integrable_gt_matrix (x y : L2Filtration L) (a b : ℝ) :
    IntervalIntegrable (fun c => conePairing (ofLatticeElement (x.step c)) y) volume a b := by
  simp only [matrix_eq_measure_matrix_identity]
  exact ⟨(integrable_gt_volume x y a b).integral_prod_left, (integrable_gt_volume x y b a).integral_prod_left⟩

theorem matrix_identity_high {x : L2Filtration L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : L2Filtration L) : conePairing x y = -R * y.firstMoment + ∫ a in -R..R, conePairing (ofLatticeElement (x.step a)) y := by
  have range : ∀ᵐ p ∂jointRankMeasure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst_joint_rank_measure]; exact a_mem_icc h₁ h₂)
  have inner : ∀ᵐ p ∂jointRankMeasure x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [matrix_eq_measure_matrix_identity]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (integrable_gt_volume x y (-R) R),
    integral_congr_ae inner, integral_add (integrable_gt_measure_bounded_step_filtrations x y) ((integrable_gt_measure_matrix_identity x y).const_mul R),
    integral_const_mul, ← measure_identity_model, ← low_identity]
  ring

end L2Filtration

end ArithmeticProofFramework
