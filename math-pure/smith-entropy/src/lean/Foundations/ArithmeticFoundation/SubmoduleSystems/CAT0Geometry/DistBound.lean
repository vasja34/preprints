-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.MaxBound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

section shiftShiftIsCompl
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include hvImpl in
private theorem mono_map_inf_le_le (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (hvImpl _).ge.trans (strict_monotone_le (f.mono.map_inf_le S T))

include hvImpl in
private theorem step_bound_in_proof_dist_bound (S : L) (y : L2Filtration L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [hvImpl S]
  exact sub_le_sub_right (mono_map_inf_le_le f hvImpl _ _) _

private theorem matrix_bound_dist_bound (S : L) (y : L2Filtration L) : conePairing (ofLatticeElement S) y ≤ conePairing (ofLatticeElement (f S)) (mapRankPreserving f hvImpl ht y) := by
  rw [step_identity_deg_identity_top_identity_gt, step_identity_deg_identity_top_identity_gt]
  exact integral_mono (integrable_gt_step _ _) (integrable_gt_step _ _) (step_bound_in_proof_dist_bound f hvImpl S y)

private theorem matrix_bound_private (x y : L2Filtration L) (a : ℝ) : conePairing (ofLatticeElement (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) ≤
    conePairing (ofLatticeElement (f (x.step a))) (mapRankPreserving f hvImpl ht y) - if a ≤ 0 then (mapRankPreserving f hvImpl ht y).firstMoment else 0 := by
  rw [measurable_snd_eq]
  exact sub_le_sub_right (matrix_bound_dist_bound f hvImpl ht _ y) _

theorem matrix_identity_finite_mass_systems (x y : L2Filtration L) :
    conePairing x y ≤ conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ∧ radius (mapRankPreserving f hvImpl ht x) = radius x := by
  refine ⟨?_, (sq_eq_sq₀ (value_nonneg _) (value_nonneg _)).1 (by rw [pow_eq_integral, pow_eq_integral, step_identity_eq])⟩
  rw [integrable_eq_step, integrable_eq_step]
  exact integral_mono (integrable_gt_step_deg_identity_top_identity_gt _ _) (integrable_gt_step_deg_identity_top_identity_gt _ _) (matrix_bound_private f hvImpl ht x y)

private theorem step_identity_dist_bound {S : L} {y : L2Filtration L} (h : conePairing (ofLatticeElement (f S)) (mapRankPreserving f hvImpl ht y) ≤ conePairing (ofLatticeElement S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [step_identity_deg_identity_top_identity_gt, step_identity_deg_identity_top_identity_gt] at h
  have ae := f_eq_volume (integrable_gt_step S y) (integrable_gt_step (f S) (mapRankPreserving f hvImpl ht y))
    (.of_forall (step_bound_in_proof_dist_bound f hvImpl S y)) h
  refine le_antisymm_mono_eq (ae.mono fun c hc => ?_) (tendsto_gt_step_l2_filtration S y b)
    (tendsto_gt_step_l2_filtration (f S) (mapRankPreserving f hvImpl ht y) b)
  simpa only [hvImpl S, sub_left_inj] using hc

theorem dist_eq_dist_bound {x y : L2Filtration L} (h : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ≤ conePairing x y) :
    jointRankMeasure (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = jointRankMeasure x y := by
  rw [integrable_eq_step, integrable_eq_step] at h
  have ae := f_eq_volume (integrable_gt_step_deg_identity_top_identity_gt x y) (integrable_gt_step_deg_identity_top_identity_gt (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y))
    (.of_forall (matrix_bound_private f hvImpl ht x y)) h
  refine measure_identity _ _ fun a b => ?_
  rw [joint_rank_measure_ici_prod_ici]
  refine step_identity_dist_bound f hvImpl ht (le_antisymm_mono_eq (ae.mono fun c hc => ?_) (tendsto_gt_step_of_lattice_element x y a)
    (tendsto_gt_step_of_lattice_element (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) a)).ge b
  simpa only [measurable_snd_eq, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hvImpl hi in
private theorem a_le_b_dist_bound {a b : L} (h : f a ≤ f b) : a ≤ b :=
  RealValuedLattice.a_le_b (by rw [RealValuedLattice.rel, ← hvImpl, ← hvImpl (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem range_map_rank_preserving : range (mapRankPreserving f hvImpl ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (a_le_b_dist_bound f hvImpl hi e.le).antisymm (a_le_b_dist_bound f hvImpl hi e.ge)
  have anti : Antitone s := fun a b hab => a_le_b_dist_bound f hvImpl hi (by rw [hs, hs]; exact y.anti hab)
  have eval_bound_in_proof : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [hvImpl, hvImpl, one_mul]
  have hStepIdentityDistBound : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, hvImpl]
  have matrix_eq_range : totalRank L = totalRank L' := by rw [totalRank, totalRank, ← hvImpl, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, L2Filtration.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CompleteRankLattice.directed_semilattice_sup_eq f.mono eval_bound_in_proof dir]
    simp only [hs]
  · rw [CompleteRankLattice.monotone_directed_eq f.mono eval_bound_in_proof anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [CompleteRankLattice.directed_semilattice_sup_eq f.mono eval_bound_in_proof anti.directed_ge, bot_identity_comp_step f hvImpl]
    simpa only [hs] using y.bot
  · simpa only [hStepIdentityDistBound] using y.integrableOn_Ioi_mul_val
  · simpa only [hStepIdentityDistBound, matrix_eq_range] using y.integrableOn_Iio_mul_sub_val
end shiftShiftIsCompl

section iInfSubtype
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C : ℝ)
  (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem mul_bound_in_proof_dist_bound (x y : L2Filtration L) {r : ℝ} (hr : 0 ≤ r) :
    integratedRelativeRank (stepStepGt f C hvImpl ht hb x) (stepStepGt f C hvImpl ht hb y) r ≤ C * integratedRelativeRank x y r := by
  rw [integratedRelativeRank, integratedRelativeRank, ← integral_const_mul]
  refine integral_mono (integrable_gt_rel _ _ r hr) ((integrable_gt_rel x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (strict_monotone_le (f.mono.map_inf_le _ _)) _).trans (hvImpl _ _ inf_le_left)

theorem dist_bound_shift_is_compl (x y : L2Filtration L) : dist (stepStepGt f C hvImpl ht hb x) (stepStepGt f C hvImpl ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (integratedRelativeRank x y r + integratedRelativeRank y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => RealValuedLattice.rel_nonneg _ _) (integral_nonneg fun _ => RealValuedLattice.rel_nonneg _ _))
  rw [dist_eq_ioi, dist_eq_ioi, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrable_on_ioi _ _).add (integrable_on_ioi _ _))
    (((integrable_on_ioi x y).add (integrable_on_ioi y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (mul_bound_in_proof_dist_bound f C hvImpl ht hb x y (le_of_lt hr)) (mul_bound_in_proof_dist_bound f C hvImpl ht hb y x (le_of_lt hr))

end iInfSubtype

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
