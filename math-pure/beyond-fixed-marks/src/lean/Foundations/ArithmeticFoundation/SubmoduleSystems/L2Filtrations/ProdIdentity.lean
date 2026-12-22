-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.StepEqIndicator
public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.FramePre
public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

def prodIdentityL2Filtrations (x y : L2Filtration L) : ℝ := ∫ p, p.1 * p.2 ∂jointRankMeasure x y

private theorem integrable_gt_prod_identity (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure x y) :=
  (mem_lp_gt_measure x y).integrable one_le_two

private theorem integrable_gt_gaussian_real (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointRankMeasure x y) :=
  (mem_lp_gt_measure x y).integrable_mul (mem_lp_gt_measure_l2_filtrations x y)

theorem prod_identity_eq_indicator (z x : L2Filtration L) {U : Set ℝ} (hU : IsUpperSet U) :
    prodIdentityL2Filtrations z (ofLatticeElement (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂jointRankMeasure z x := by
  have law := measure_identity_step_eq_indicator _ _ monotone_id_step_eq_indicator (indicator_in_proof_step_eq_indicator hU) z x
  rw [monotone_id_eq_x] at law
  have measurableGtENNReal : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((indicator_in_proof_step_eq_indicator hU).mono.measurable.comp measurable_snd)
  rw [prodIdentityL2Filtrations, step_eq_indicator x hU, law, integral_map measurableGtENNReal.aemeasurable (by fun_prop)]
  rfl

theorem prod_identity_eq_integral (z x : L2Filtration L) (a : ℝ) :
    prodIdentityL2Filtrations z (ofLatticeElement (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointRankMeasure z x := by
  rw [← ici_eq_step_step_eq_indicator, prod_identity_eq_indicator z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem prod_identity_eq_integral_prod_identity (z x : L2Filtration L) : prodIdentityL2Filtrations z (ofLatticeElement ⊤) = ∫ p, p.1 ∂jointRankMeasure z x := by
  simpa [x.top] using prod_identity_eq_indicator z x isUpperSet_univ

theorem prod_identity_identity_prod_identity (z x : L2Filtration L) : prodIdentityL2Filtrations z x = integratedDegree (fun S => prodIdentityL2Filtrations z (ofLatticeElement S)) x := by
  simp only [integratedDegree, prod_identity_eq_integral, prod_identity_eq_integral_prod_identity z x]
  rw [ioi_eq_integral (integrable_gt_step_deg_identity_top_identity_gt measurable_snd measurable_fst (integrable_gt_prod_identity z x) (integrable_gt_gaussian_real z x)),
    integral_identity_aeval_eq_range measurable_snd measurable_fst (integrable_gt_prod_identity z x) (integrable_gt_gaussian_real z x), prodIdentityL2Filtrations]

private theorem integral_eq_step_prod_identity (z : L2Filtration L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂jointRankMeasure z (ofLatticeElement S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂jointRankMeasure z (ofLatticeElement S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (ofLatticeElement S).step 1 = S := step_eq_s S one_pos le_rfl
  congr 1
  · rw [← one, ← joint_rank_measure_ici_prod_ici, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← measure_eq_step_l2_filtrations z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem integrable_eq_step_prod_identity (z : L2Filtration L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      prodIdentityL2Filtrations z (ofLatticeElement S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have measurableGtENNReal : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (jointRankMeasure z (ofLatticeElement S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have is_integral_iff : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (jointRankMeasure z (ofLatticeElement S)) :=
    ((integrable_gt_prod_identity z (ofLatticeElement S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← integral_eq_step_prod_identity]
  refine ⟨integrable_gt_step_deg_identity_top_identity_gt measurable_fst measurableGtENNReal int is_integral_iff, ?_⟩
  rw [integral_identity_aeval_eq_range measurable_fst measurableGtENNReal int is_integral_iff]
  simpa only [step_eq_s S one_pos le_rfl, mul_comm] using prod_identity_eq_integral z (ofLatticeElement S) 1

theorem prod_identity_eq_zero (z : L2Filtration L) : prodIdentityL2Filtrations z (ofLatticeElement ⊥) = 0 := by
  simp [(integrable_eq_step_prod_identity z ⊥).2, CompleteRankLattice.val_bot]

theorem prod_identity_bound_prod_identity (z : L2Filtration L) (S T : L) :
    prodIdentityL2Filtrations z (ofLatticeElement S) + prodIdentityL2Filtrations z (ofLatticeElement T) ≤ prodIdentityL2Filtrations z (ofLatticeElement (S ⊔ T)) + prodIdentityL2Filtrations z (ofLatticeElement (S ⊓ T)) := by
  simp only [(integrable_eq_step_prod_identity z _).2]
  rw [← integral_add (integrable_eq_step_prod_identity z _).1 (integrable_eq_step_prod_identity z _).1,
    ← integral_add (integrable_eq_step_prod_identity z _).1 (integrable_eq_step_prod_identity z _).1]
  refine integral_mono ((integrable_eq_step_prod_identity z _).1.add (integrable_eq_step_prod_identity z _).1)
    ((integrable_eq_step_prod_identity z _).1.add (integrable_eq_step_prod_identity z _).1) fun a => ?_
  have h₁ := RealValuedLattice.add_bound_a_eq_top_l2_filtrations (z.step a) S T
  have h₂ := RealValuedLattice.val_sup_add_val_inf S T
  dsimp only
  split_ifs <;> linarith

theorem prod_identity_bound (z : L2Filtration L) {x y : L2Filtration L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    prodIdentityL2Filtrations z x + prodIdentityL2Filtrations z y ≤ prodIdentityL2Filtrations z (convolution x y) := by
  rw [prod_identity_identity_prod_identity z x, prod_identity_identity_prod_identity z y, prod_identity_identity_prod_identity z (convolution x y)]
  exact deg_bound_in_proof_frame_pre _ ⊤ (prod_identity_eq_zero z) (fun S _ T _ => prod_identity_bound_prod_identity z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
