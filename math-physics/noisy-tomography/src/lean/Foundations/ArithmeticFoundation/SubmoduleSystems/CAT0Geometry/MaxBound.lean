-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.DegIdentityTopIdentityGt
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.UnivEqProj

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem matrix_bound_shift_is_compl (x : L2Filtration L) (S T : L) :
    conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement T) x ≤ conePairing (ofLatticeElement (S ⊔ T)) x + conePairing (ofLatticeElement (S ⊓ T)) x := by
  have int := fun U => integrable_gt_step U x
  simp only [step_identity_deg_identity_top_identity_gt]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := RealValuedLattice.add_bound_a_eq_top_l2_filtrations (x.step a) S T
  have h₂ := RealValuedLattice.val_sup_add_val_inf S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem dist_identity_max_bound (S T : L) : dist (ofLatticeElement S) (ofLatticeElement T) = √(RealValuedLattice.rankDistance S T) := by
  rw [← dist_identity_deg_identity_top_identity_gt, Real.sqrt_sq dist_nonneg]

theorem matrix_top_identity (S T : L) (x : L2Filtration L) :
    |conePairing (ofLatticeElement S) x - conePairing (ofLatticeElement T) x| ≤ radius x * √(RealValuedLattice.rankDistance S T) := by
  rw [matrix_identity _ x, matrix_identity _ x, ← dist_identity_max_bound]
  exact matrix_le_dist_distance_under_scaling x _ _

private theorem step_bound_in_proof_max_bound (S : L) {x y : L2Filtration L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (strict_monotone_le (inf_le_inf_left S (h a))) _

theorem matrix_bound_finite_mass_systems (S : L) {x y : L2Filtration L} (h : x ≤ y) : conePairing (ofLatticeElement S) x ≤ conePairing (ofLatticeElement S) y := by
  rw [step_identity_deg_identity_top_identity_gt, step_identity_deg_identity_top_identity_gt]
  exact integral_mono (integrable_gt_step S x) (integrable_gt_step S y) (step_bound_in_proof_max_bound S h)

theorem x_eq_y_shift_is_compl {x y : L2Filtration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  rw [← top_identity_deg_identity_top_identity_gt, ← top_identity_deg_identity_top_identity_gt, step_identity_deg_identity_top_identity_gt, step_identity_deg_identity_top_identity_gt] at hm
  have ae := f_eq_volume (integrable_gt_step ⊤ x) (integrable_gt_step ⊤ y)
    (.of_forall (step_bound_in_proof_max_bound ⊤ h)) hm
  refine x_eq_y_comp_step (Measure.dense_of_ae ae) fun a ha => RealValuedLattice.a_eq_b_directed_partial_sups (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem s_le_step_max_bound (x : L2Filtration L) (S : L) : conePairing (ofLatticeElement S) x ≤ conePairing (ofLatticeElement (x.step 0)) x ∧
    (conePairing (ofLatticeElement (x.step 0)) x ≤ conePairing (ofLatticeElement S) x → S ≤ x.step 0) := by
  have int := fun U => integrable_gt_step U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (strict_monotone_le inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (strict_monotone_le inf_le_right) _
  simp only [step_identity_deg_identity_top_identity_gt]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := f_eq_volume (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (RealValuedLattice.a_le_b (by rw [RealValuedLattice.rel]; linarith)).trans (x.anti hbc.le)

theorem s_le_step_shift_is_compl (x : L2Filtration L) (a : ℝ) (S : L) :
    conePairing (ofLatticeElement S) x - a * val S ≤ conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ∧
    (conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ≤ conePairing (ofLatticeElement S) x - a * val S → S ≤ x.step a) := by
  simpa only [matrix_identity_bounded_step_filtrations, matrix_identity_eq, nat_abs_eq_step, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    s_le_step_max_bound (x.shift (-a)) S

theorem max_bound_shift_is_compl {x y : L2Filtration L} (h : ∀ a, 0 ≤ conePairing (ofLatticeElement (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.rankMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).rankMeasure := by
  have revInProof : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (jointRankMeasure x y) :=
    ((integrable_gt_prod_identity x y).sub (integrable_const c)).pos_part
  have hIntegrableEqInt : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (jointRankMeasure x y) :=
    ((integrable_gt_measure_matrix_identity x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have rangeInt : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (jointRankMeasure x y) :=
    (((integrable_gt_prod_identity x y).add (integrable_gt_measure_matrix_identity x y)).sub (integrable_const c)).pos_part
  rw [measure_identity_is_closed_membership, ← map_fst_joint_rank_measure x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [matrix_eq_measure_matrix_identity, ← integral_add revInProof hIntegrableEqInt]
  refine integral_mono (revInProof.add hIntegrableEqInt) rangeInt fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
