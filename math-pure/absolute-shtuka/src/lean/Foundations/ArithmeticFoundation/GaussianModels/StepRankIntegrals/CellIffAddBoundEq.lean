-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MeasurableSetIciMeasureRealComplTheory
variable {L : Type*} [CompleteRankLattice L]

section FilterLamCondition
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

private theorem tendsto_gt_real_private {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n)) (anti : Antitone s) :
    Tendsto (fun n => ρ.real (s n)) atTop (𝓝 (ρ.real (⋂ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hs n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)

theorem tendsto_gt_real (a : ℝ) :
    Tendsto (fun n : ℕ => ρ.real (Ici (a - 1 / (n + 1)))) atTop (𝓝 (ρ.real (Ici a))) := by
  have e : ⋂ n : ℕ, Ici (a - 1 / (n + 1)) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_forall_pos_le_add fun ε hε => ?_, fun h n => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h n]
    · linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
  rw [← e]
  refine tendsto_gt_real_private (fun _ => measurableSet_Ici) fun m n h => Ici_subset_Ici.2 ?_
  exact sub_le_sub_left (Nat.one_div_le_one_div h) a

theorem tendsto_gt_real_cell_iff_add_bound_eq : Tendsto (fun n : ℕ => ρ.real (Ici (n : ℝ))) atTop (𝓝 0) := by
  have e : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := eq_empty_of_forall_notMem fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact hn.not_ge (mem_iInter.1 ht n)
  have := tendsto_gt_real_private (ρ := ρ) (s := fun n : ℕ => Ici (n : ℝ)) (fun _ => measurableSet_Ici)
    fun m n h => Ici_subset_Ici.2 (Nat.cast_le.2 h)
  rwa [e, measureReal_empty] at this

theorem tendsto_gt_real_step_rank_integrals : Tendsto (fun n : ℕ => ρ.real (Ici (-n : ℝ))) atTop (𝓝 (ρ.real univ)) := by
  have e : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  rw [← e]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop fun m n h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h)))

private theorem integrable_on_gt_real {f : ℝ → ℝ} (hf : Measurable f) (h : MemLp f 2 ρ) :
    IntegrableOn (fun t => t * ρ.real {a | t ≤ f a}) (Ioi 0) := by
  have anti : Antitone fun t => ρ.real {a | t ≤ f a} :=
    fun s t hst => measureReal_mono fun a ha => le_trans hst ha
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable, ?_⟩
  have pos : Measurable fun a => max (f a) 0 := hf.max measurable_const
  have matrixBoundIntegralLeReal := lintegral_rpow_eq_lintegral_meas_le_mul ρ (f := fun a => max (f a) 0)
    (ae_of_all _ fun a => le_max_right _ 0) pos.aemeasurable two_pos
  have fin : ∫⁻ a, ENNReal.ofReal (max (f a) 0 ^ (2 : ℝ)) ∂ρ < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun a => ENNReal.ofReal_le_ofReal ?_) h.integrable_sq.lintegral_lt_top
    rw [Real.rpow_two, ← sq_abs (f a)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
  rw [matrixBoundIntegralLeReal] at fin
  have powLeAck := ENNReal.lt_top_of_mul_ne_top_right fin.ne (by simp)
  rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    mul_nonneg (le_of_lt ht) measureReal_nonneg)]
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_) powLeAck
  have e : {a | t ≤ max (f a) 0} = {a | t ≤ f a} := by
    ext a
    simp [(mem_Ioi.1 ht).not_ge]
  rw [e, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num
end FilterLamCondition

theorem antitone_anti {s : ℝ → L} (anti : Antitone s) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : MemLp (fun a : ℝ => a) 2 ρ) (hvImpl : ∀ a, val (s a) = ρ.real (Ici a)) (hm : totalRank L = ρ.real univ) :
    IsL2Filtration s := by
  have hvalImpl : Antitone fun a => val (s a) := fun a b h => RealValuedLattice.strict_monotone_le (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine RealValuedLattice.a_eq_b_directed_partial_sups (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    rw [hvImpl]
    refine ge_of_tendsto' (tendsto_gt_real a) fun n => ?_
    rw [← hvImpl]
    exact RealValuedLattice.strict_monotone_le (iInf₂_le (a - 1 / (n + 1)) (sub_lt_self a Nat.one_div_pos_of_nat))
  · refine CompleteRankLattice.a_eq_top ?_
    rw [hm]
    exact le_of_tendsto' tendsto_gt_real_step_rank_integrals fun n => (hvImpl _).ge.trans (RealValuedLattice.strict_monotone_le (le_iSup s _))
  · exact CompleteRankLattice.a_eq_bot (ge_of_tendsto' (tendsto_gt_real_cell_iff_add_bound_eq (ρ := ρ)) fun n =>
      (RealValuedLattice.strict_monotone_le (iInf_le s _)).trans (hvImpl _).le)
  · simp only [hvImpl]
    exact integrable_on_gt_real measurable_id hρ
  · have neg : IntegrableOn (fun t => -t * ρ.real {a | -t ≤ -a}) (Iio 0) := by
      have h := integrable_on_gt_real measurable_neg hρ.neg
      rw [← neg_zero] at h
      exact h.comp_neg_Iio
    refine Integrable.mono' neg (measurable_id.mul (measurable_const.sub hvalImpl.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (CompleteRankLattice.le_top_ord_nonneg_le _))),
      ← neg_mul, hvImpl, hm, ← measureReal_compl measurableSet_Ici, compl_Ici]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun t ht => ?_) (neg_nonneg.2 (le_of_lt ha))
    exact neg_le_neg (le_of_lt ht)

theorem add_bound_cell_iff_add_bound_eq {A B : L} (h : Disjoint A B) (S : L) : val (S ⊓ A) + val (S ⊓ B) ≤ val (S ⊓ (A ⊔ B)) := by
  have := RealValuedLattice.add_bound_a_eq_top_l2_filtrations S A B
  rwa [h.eq_bot, inf_bot_eq, CompleteRankLattice.val_bot, add_zero] at this

theorem cell_iff_comap_submodule {A B : L} (h : Disjoint A B) (S : L) :
    S = S ⊓ A ⊔ S ⊓ B ↔ val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  have parts : val (S ⊓ A ⊔ S ⊓ B) = val (S ⊓ A) + val (S ⊓ B) := by
    have := RealValuedLattice.val_sup_add_val_inf (S ⊓ A) (S ⊓ B)
    rwa [(h.mono inf_le_right inf_le_right).eq_bot, CompleteRankLattice.val_bot, add_zero] at this
  rw [← parts]
  exact ⟨fun e => (congrArg val e).le,
    fun e => (RealValuedLattice.a_eq_b_directed_partial_sups (sup_le inf_le_left inf_le_left) e).symm⟩

theorem cell_iff_add_bound_eq {A B S T : L} (h : Disjoint A B) (hS : S = S ⊓ A ⊔ S ⊓ B) (hT : T = T ⊓ A ⊔ T ⊓ B) :
    S ⊓ T = S ⊓ T ⊓ A ⊔ S ⊓ T ⊓ B := by
  rw [cell_iff_comap_submodule h] at *
  have hA := RealValuedLattice.add_bound_a_eq_top_l2_filtrations A S T
  have hB := RealValuedLattice.add_bound_a_eq_top_l2_filtrations B S T
  have sup := (add_bound_cell_iff_add_bound_eq h (S ⊔ T)).trans (RealValuedLattice.strict_monotone_le inf_le_left)
  have := RealValuedLattice.val_sup_add_val_inf S T
  simp only [inf_comm A, inf_comm B] at hA hB
  linarith

end ArithmeticProofFramework.MeasurableSetIciMeasureRealComplTheory
