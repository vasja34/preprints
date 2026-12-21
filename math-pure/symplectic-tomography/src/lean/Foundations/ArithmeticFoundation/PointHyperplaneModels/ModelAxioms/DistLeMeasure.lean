-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

theorem integral_eq_ioc {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hf : ∀ a, f a = f (δ * ⌈a / δ⌉))
    (low : ∀ a ≤ -(r * δ), f a = 0) (high : ∀ a > r * δ, f a = 0) :
    ∫ a, f a = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (i * δ) := by
  have mem : ∀ (i : ℤ) a, a ∈ Ioc ((i - 1) * δ) (i * δ) ↔ ⌈a / δ⌉ = i := fun i a => by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ, mem_Ioc]
  have split : f = fun a => ∑ i ∈ Finset.Ioc (-(r : ℤ)) r,
      (Ioc ((i - 1) * δ) (i * δ)).indicator (fun _ => f (i * δ)) a := by
    funext a
    simp only [indicator_apply, mem, Finset.sum_ite_eq, Finset.mem_Ioc]
    split_ifs with h
    · rw [hf a, mul_comm]
    · rcases not_and_or.1 h with h | h
      · refine low a ?_
        have := Int.ceil_le.1 (not_lt.1 h)
        rw [div_le_iff₀ hδ] at this
        simpa using this
      · refine high a ?_
        have := Int.lt_ceil.1 (not_le.1 h)
        rw [lt_div_iff₀ hδ] at this
        simpa using this
  rw [split, integral_finsetSum _ fun i _ =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc, ← split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
  ring

namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

theorem exists_hx_step {x : L2Filtration L} (hx : (range x.step).Finite) : ∃ R : ℝ≥0, LowStepFtopData x R := by
  have hx' : (x.step '' univ).Finite := by rwa [image_univ]
  obtain ⟨b, -, hminImpl⟩ := Set.Finite.exists_minimalFor' x.step univ hx' univ_nonempty
  obtain ⟨c, -, hmax⟩ := Set.Finite.exists_maximalFor' x.step univ hx' univ_nonempty
  have hb : x.step b = ⊥ := by
    refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
    rcases le_total b a with h | h
    exacts [hminImpl trivial (x.anti h), x.anti h]
  have hc : x.step c = ⊤ := by
    refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
    rcases le_total c a with h | h
    exacts [x.anti h, hmax trivial (x.anti h)]
  refine ⟨⟨|b| + |c|, by positivity⟩, fun a ha => top_le_iff.1 (hc ▸ x.anti ?_),
    fun a ha => le_bot_iff.1 (hb ▸ x.anti ?_)⟩
  · change a ≤ -(|b| + |c|) at ha
    linarith [neg_abs_le c, abs_nonneg b]
  · change |b| + |c| < a at ha
    linarith [le_abs_self b, abs_nonneg c]

theorem integrable_gt_step_dist_le_measure {x : L2Filtration L} (hx : (range x.step).Finite) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    Integrable fun a => χ (x.step a) := by
  classical
  obtain ⟨R, hR⟩ := exists_hx_step hx
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset,
      (x.step ⁻¹' {S} ∩ Icc (-(R : ℝ)) R).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single_of_mem (x.step a) (show x.step a ∈ hx.toFinset by simp)]
    swap
    · intro S _ hS
      apply indicator_of_notMem
      exact fun h => hS h.1.symm
    by_cases ha : a ∈ Icc (-(R : ℝ)) R
    · rw [indicator_of_mem (by exact ⟨rfl, ha⟩)]
    · rw [indicator_of_notMem (show a ∉ x.step ⁻¹' {x.step a} ∩ Icc (-(R : ℝ)) R from fun h => ha h.2)]
      rcases not_and_or.1 ha with h | h
      · rw [hR.low a (not_le.1 h).le, h₁]
      · rw [hR.high a (not_le.1 h), h₀]
  rw [split]
  refine integrable_finsetSum _ fun S _ => IntegrableOn.integrable_indicator
    (integrableOn_const ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne) ?_
  exact (ordConnected_singleton.preimage_anti x.anti).measurableSet.inter measurableSet_Icc

theorem add_identity (x y : L2Filtration L) : (x ⊞₂ y).firstMoment = x.firstMoment + y.firstMoment := by
  rw [firstMoment, measure_identity_is_closed_membership, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_gt_prod_identity x y) (integrable_gt_measure_matrix_identity x y), ← measure_identity_first_moment, ← measure_identity_model]

theorem measure_eq_rel_dist_le_measure (x y : L2Filtration L) (a : ℝ) :
    (jointRankMeasure x y).real (Ici a ×ˢ Iio a) = rel (x.step a) (y.step a) := by
  have h := measureReal_union (μ := jointRankMeasure x y) (s₁ := Ici a ×ˢ Iio a) (s₂ := Ici a ×ˢ Ici a)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, measure_eq_step_mem_lp_gt_measure, joint_rank_measure_ici_prod_ici] at h
  rw [rel, h, add_sub_cancel_right]

theorem max_eq_rel (x y : L2Filtration L) :
    ∫ p, max (p.1 - p.2) 0 ∂jointRankMeasure x y = ∫ a, rel (x.step a) (y.step a) := by
  have hs : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.fst)
  have h₁ := Measure.prod_apply (μ := jointRankMeasure x y) (ν := volume) hs
  have h₂ := Measure.prod_apply_symm (μ := jointRankMeasure x y) (ν := volume) hs
  have e₁ : ∀ p : ℝ × ℝ, volume (Prod.mk p ⁻¹' {q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}) =
      ENNReal.ofReal (max (p.1 - p.2) 0) := fun p => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, ← Real.volume_Ioc]
    rfl
  have e₂ : ∀ a : ℝ, jointRankMeasure x y ((fun p => (p, a)) ⁻¹' {q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}) =
      ENNReal.ofReal (rel (x.step a) (y.step a)) := fun a => by
    rw [← measure_eq_rel_dist_le_measure, ofReal_measureReal]
    congr 1
    ext p
    simp [and_comm]
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => strict_monotone_le (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => strict_monotone_le (inf_le_inf (x.anti h) (y.anti h))
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p : ℝ × ℝ => max (p.1 - p.2) 0)
      (.of_forall fun p => le_max_right _ _) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (f := fun a => rel (x.step a) (y.step a)) (.of_forall fun a => rel_nonneg _ _)
      (m₁.measurable.sub m₂.measurable).aestronglyMeasurable]
  simp only [← e₁, ← e₂]
  rw [← h₁, ← h₂]

theorem measure_eq_rel {x y : L2Filtration L} (h : x.firstMoment = y.firstMoment) :
    ∫ p, |p.1 - p.2| ∂jointRankMeasure x y = 2 * ∫ a, rel (x.step a) (y.step a) := by
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointRankMeasure x y) := (integrable_gt_prod_identity x y).sub (integrable_gt_measure_matrix_identity x y)
  have e : ∀ p : ℝ × ℝ, |p.1 - p.2| = 2 * max (p.1 - p.2) 0 - (p.1 - p.2) := fun p => by
    rcases le_total 0 (p.1 - p.2) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp only [e]
  rw [integral_sub (int.pos_part.const_mul 2) int, integral_const_mul, max_eq_rel,
    integral_sub (integrable_gt_prod_identity x y) (integrable_gt_measure_matrix_identity x y), ← measure_identity_first_moment, ← measure_identity_model, h, sub_self, sub_zero]

theorem dist_le_measure {x y : L2Filtration L} {R : ℝ} (hx : LowStepFtopData x R) (hy : LowStepFtopData y R) :
    dist x y ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointRankMeasure x y ∧
      radius y ^ 2 - radius x ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointRankMeasure x y := by
  have r₁ : ∀ᵐ p ∂jointRankMeasure x y, p.1 ∈ Icc (-R) R := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [map_fst_joint_rank_measure]; exact a_mem_icc (hx.low _ le_rfl) hx.high)
  have r₂ : ∀ᵐ p ∂jointRankMeasure x y, p.2 ∈ Icc (-R) R := ae_of_ae_map measurable_snd.aemeasurable
    (by rw [map_snd_joint_rank_measure]; exact a_mem_icc (hy.low _ le_rfl) hy.high)
  have int := (((integrable_gt_prod_identity x y).sub (integrable_gt_measure_matrix_identity x y)).abs).const_mul (2 * R)
  rw [← integral_const_mul]
  constructor
  · rw [dist_sq_eq_integral_sq_sub]
    refine integral_mono_ae ((mem_lp_gt_measure x y).sub (mem_lp_gt_measure_l2_filtrations x y)).integrable_sq int ?_
    filter_upwards [r₁, r₂] with p h₁ h₂
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) (abs_nonneg _)
  · rw [pow_eq_integral, pow_eq_integral, ← map_snd_joint_rank_measure x y, ← map_fst_joint_rank_measure x y,
      integral_map measurable_snd.aemeasurable (by fun_prop), integral_map measurable_fst.aemeasurable (by fun_prop),
      ← integral_sub (mem_lp_gt_measure_l2_filtrations x y).integrable_sq (mem_lp_gt_measure x y).integrable_sq]
    refine integral_mono_ae ((mem_lp_gt_measure_l2_filtrations x y).integrable_sq.sub (mem_lp_gt_measure x y).integrable_sq) int ?_
    filter_upwards [r₁, r₂] with p h₁ h₂
    calc p.2 ^ 2 - p.1 ^ 2 = -(p.1 + p.2) * (p.1 - p.2) := by ring
      _ ≤ |-(p.1 + p.2)| * |p.1 - p.2| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 2 * R * |p.1 - p.2| := mul_le_mul_of_nonneg_right
        (abs_le.2 ⟨by linarith [h₁.2, h₂.2], by linarith [h₁.1, h₂.1]⟩) (abs_nonneg _)

end L2Filtration
end ArithmeticProofFramework
