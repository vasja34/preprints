-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.UltrafilterSubmoduleSystemProduct
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.FinrankBoundEqMatrix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
open RadialMetricAction
theorem matrix_bound_shift_is_compl (x : L2Filtration L) (S T : L) :
    conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement T) x ≤ conePairing (ofLatticeElement (S ⊔ T)) x + conePairing (ofLatticeElement (S ⊓ T)) x := InfEqLeftStepTheory.matrix_bound_shift_is_compl x S T
theorem deg_identity_top_identity_gt (z x : L2Filtration L) : conePairing z x = integratedDegree (fun S => conePairing (ofLatticeElement S) x) z := InfEqLeftStepTheory.deg_identity_top_identity_gt z x
theorem top_identity_deg_identity_top_identity_gt (x : L2Filtration L) : conePairing (ofLatticeElement ⊤) x = x.firstMoment := by rw [top_eq_const, matrix_eq_mul, one_mul]
theorem matrix_top_identity (S T : L) (x : L2Filtration L) :
    |conePairing (ofLatticeElement S) x - conePairing (ofLatticeElement T) x| ≤ radius x * √(RealValuedLattice.rankDistance S T) := InfEqLeftStepTheory.matrix_top_identity S T x
theorem matrix_bound_finite_mass_systems (S : L) {x y : L2Filtration L} (h : x ≤ y) : conePairing (ofLatticeElement S) x ≤ conePairing (ofLatticeElement S) y := InfEqLeftStepTheory.matrix_bound_finite_mass_systems S h
theorem card_bound_shift_is_compl {x y : L2Filtration L} (h : x ≤ y) : x.firstMoment ≤ y.firstMoment := by simpa [top_identity_deg_identity_top_identity_gt] using matrix_bound_finite_mass_systems ⊤ h
theorem x_eq_y_shift_is_compl {x y : L2Filtration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := InfEqLeftStepTheory.x_eq_y_shift_is_compl h hm
theorem s_le_step_shift_is_compl (x : L2Filtration L) (a : ℝ) (S : L) :
    conePairing (ofLatticeElement S) x - a * val S ≤ conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ∧
    (conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ≤ conePairing (ofLatticeElement S) x - a * val S → S ≤ x.step a) := InfEqLeftStepTheory.s_le_step_shift_is_compl x a S

theorem IsOpposite.symm {x x' : L2Filtration L} (h : IsOpposite x x') : IsOpposite x' x := (box_mid_identity_eq _ _).trans h
theorem IsOpposite.smul {x x' : L2Filtration L} (h : IsOpposite x x') (a : ℝ≥0) : IsOpposite (a • x) (a • x') := value_eq_zero_prod_mk_left_hn h a
theorem IsOpposite.cast_gt_ne_sec {x x' : L2Filtration L} (h : IsOpposite x x') : x'.rankMeasure = x.rankMeasure.map Neg.neg := InfEqLeftStepTheory.neg_identity h
theorem IsOpposite.e_nn_real_le_ball {x x' : L2Filtration L} (h : IsOpposite x x') : x'.firstMoment = -x.firstMoment := InfEqLeftStepTheory.neg_identity_integral_map_eq h
theorem IsOpposite.is_compl_linear_map {x x' : L2Filtration L} (h : IsOpposite x x') {a : ℝ} (ha : x.rankMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := InfEqLeftStepTheory.is_compl_step_value_eq_zero h ha
theorem IsOpposite.is_compl_mem_ioi {x x' : L2Filtration L} (h : IsOpposite x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := InfEqLeftStepTheory.is_compl_mem_ioi_value_eq_zero h a
theorem matrix_in_proof_shift_is_compl {x x' : L2Filtration L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := InfEqLeftStepTheory.matrix_in_proof_shift_is_compl hD h
theorem IsOpposite.comp {x x' : L2Filtration L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hφ' : PrimesPminLogPminData fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := InfEqLeftStepTheory.measurable_mono h φ hφ hφ'
theorem IsOpposite.matrix_nonpos {x x' : L2Filtration L} (h : IsOpposite x x') (z : L2Filtration L) : conePairing z x + conePairing z x' ≤ 0 := matrix_nonpos_prod_mk_left_hn h z
theorem IsOpposite.s_eq_step {x x' : L2Filtration L} (h : IsOpposite x x') (z : L2Filtration L) : PairingsCancelOnSteps x x' z ↔ conePairing z x + conePairing z x' = 0 :=
  InfEqLeftStepTheory.s_eq_step h z
theorem IsOpposite.iff_step_add_comm {x x' : L2Filtration L} (h : IsOpposite x x') {z : L2Filtration L} : PairingsCancelOnSteps x x' z ↔ IdealIndRenameBindData x x' z := h.s_eq_step z
theorem IsOpposite.s_eq_step_shift_is_compl {x x' : L2Filtration L} (h : IsOpposite x x') (S : L) : PairingsCancelAt x x' S ↔
    ∀ a, x.rankMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := InfEqLeftStepTheory.s_eq_step_shift_is_compl h S
theorem PairingsCancelAt.symm {x x' : L2Filtration L} {S : L} (h : PairingsCancelAt x x' S) : PairingsCancelAt x' x S := (add_comm _ _).trans h
theorem PairingsCancelOnSteps.symm {x x' z : L2Filtration L} (h : PairingsCancelOnSteps x x' z) : PairingsCancelOnSteps x' x z := fun a => (h a).symm
theorem IsOpposite.sup_closed_inclusion {x x' : L2Filtration L} (h : IsOpposite x x') : PairingsCancelAt x x' ⊥ ∧ PairingsCancelAt x x' ⊤ ∧
    SupClosed {S | PairingsCancelAt x x' S} ∧ InfClosed {S | PairingsCancelAt x x' S} ∧
    RealValuedLattice.rankClosure {S | PairingsCancelAt x x' S} ⊆ {S | PairingsCancelAt x x' S} := InfEqLeftStepTheory.sup_closed_inclusion h
theorem IsOpposite.shift_const {x x' : L2Filtration L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hφ' : PrimesPminLogPminData fun a => -φ (-a))
    {S : L} (hS : PairingsCancelAt x x' S) : PairingsCancelAt (L2Filtration.comp φ hφ x) (L2Filtration.comp _ hφ' x') S := InfEqLeftStepTheory.shift_const h φ hφ hφ' hS
section Shift
variable {n n' x y z : L2Filtration L} (h : IsOpposite n n')
include h
theorem IsOpposite.const_smul_shift_is_compl : PairingsCancelOnSteps n n' n := h.iff_step_add_comm.2 (matrix_identity_smul h)
theorem IsOpposite.const_smul_const : PairingsCancelOnSteps n n' n' := h.symm.const_smul_shift_is_compl.symm
theorem IsOpposite.const_in_proof_shift_is_compl (c : ℝ) : PairingsCancelOnSteps n n' (const c) :=
  (h.s_eq_step _).2 (by rw [matrix_eq_mul, matrix_eq_mul, h.e_nn_real_le_ball]; ring)
theorem IsOpposite.smul_step (hx : PairingsCancelOnSteps n n' x) (a : ℝ≥0) : PairingsCancelOnSteps n n' (a • x) :=
  h.iff_step_add_comm.2 ((h.iff_step_add_comm.1 hx).smul a)
theorem IsOpposite.step_in_proof (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) : PairingsCancelOnSteps n n' (x ⊞₂ y) :=
  h.iff_step_add_comm.2 (IdealIndRenameBindData.box h (h.iff_step_add_comm.1 hx) (h.iff_step_add_comm.1 hy))
theorem IsOpposite.smul_step_condition_shift_is_compl : IsCompleteCAT0.IsClosedConvexNonempty {z | PairingsCancelOnSteps n n' z} := by
  simpa only [h.iff_step_add_comm] using is_closed_proj_identity h
theorem IsOpposite.smul_step_condition (hx : PairingsCancelOnSteps n n' x) (a : ℝ≥0) : PairingsCancelOnSteps (a • n) (a • n') x :=
  (h.smul a).iff_step_add_comm.2 ((h.iff_step_add_comm.1 hx).step_condition a)
theorem IsOpposite.x_identity_shift_is_compl (hx : PairingsCancelOnSteps n n' x) : x ⊞₂ n ⊞₂ n' = x := IdealIndRenameBindData.equiv_eq_zero h (h.iff_step_add_comm.1 hx)
theorem IsOpposite.matrix_identity_shift_is_compl (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) : conePairing n (x ⊞₂ y) = conePairing n x + conePairing n y :=
  IdealIndRenameBindData.matrix_identity_shift_is_compl h (h.iff_step_add_comm.1 hx) (h.iff_step_add_comm.1 hy)
theorem IsOpposite.matrix_bound (hx : PairingsCancelOnSteps n n' x) (hz : PairingsCancelOnSteps n n' z) : conePairing z (x ⊞₂ n) = conePairing z x + conePairing z n :=
  IdealIndRenameBindData.matrix_bound h (h.iff_step_add_comm.1 hx) (h.iff_step_add_comm.1 hz)
theorem IsOpposite.dist_bound (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  IdealIndRenameBindData.dist_bound h (h.iff_step_add_comm.1 hx) (h.iff_step_add_comm.1 hy)
theorem IsOpposite.elim_shift_eq (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  IdealIndRenameBindData.elim_in_proof h (h.iff_step_add_comm.1 hx) (h.iff_step_add_comm.1 hy)
end Shift
theorem IsOpposite.equiv_eq_zero {x x' z z' : L2Filtration L} (h : IsOpposite x x') (hz : PairingsCancelOnSteps x x' z) (hz' : PairingsCancelOnSteps x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' := by rw [← h.x_identity_shift_is_compl hz, e, h.x_identity_shift_is_compl hz']

section shiftShiftIsCompl
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem matrix_identity_finite_mass_systems (x y : L2Filtration L) :
    conePairing x y ≤ conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ∧ radius (mapRankPreserving f hvImpl ht x) = radius x := InfEqLeftStepTheory.matrix_identity_finite_mass_systems f hvImpl ht x y
theorem lipschitz_with_mk_one_eq (t : ℝ≥0) (x : L2Filtration L) : mapRankPreserving f hvImpl ht (t • x) = t • mapRankPreserving f hvImpl ht x := eval_iff_identity_comp_step f hvImpl ht t x
theorem value_eq_zero_shift_is_compl : mapRankPreserving f hvImpl ht 0 = 0 := const_identity_l2_filtrations f hvImpl ht 0
theorem lipschitz_with_in_proof : LipschitzWith 1 (mapRankPreserving f hvImpl ht) := by
  refine LipschitzWith.mk_one fun x y => (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  have := (matrix_identity_finite_mass_systems f hvImpl ht x y).1
  rw [integrable_on_eq_ioi, integrable_on_eq_ioi, (matrix_identity_finite_mass_systems f hvImpl ht x y).2, (matrix_identity_finite_mass_systems f hvImpl ht y x).2]
  linarith
theorem dist_identity_shift_is_compl {x y : L2Filtration L} (h : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = conePairing x y) :
    dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [integrable_on_eq_ioi, integrable_on_eq_ioi, (matrix_identity_finite_mass_systems f hvImpl ht x y).2, (matrix_identity_finite_mass_systems f hvImpl ht y x).2, h]
theorem lipschitz_with_matrix_eq {x y : L2Filtration L} (h : dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = dist x y) :
    mapRankPreserving f hvImpl ht (x ⊞₂ y) = mapRankPreserving f hvImpl ht x ⊞₂ mapRankPreserving f hvImpl ht y :=
  box_mid_eq (lipschitz_with_in_proof f hvImpl ht) (lipschitz_with_mk_one_eq f hvImpl ht) h
theorem dist_identity_eq (x y : L2Filtration L) (h : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = conePairing x y) :
    mapRankPreserving f hvImpl ht (x ⊞₂ y) = mapRankPreserving f hvImpl ht x ⊞₂ mapRankPreserving f hvImpl ht y :=
  lipschitz_with_matrix_eq f hvImpl ht (dist_identity_shift_is_compl f hvImpl ht h)
theorem dist_eq_shift_is_compl {x y : L2Filtration L} (h : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ≤ conePairing x y) :
    jointRankMeasure (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = jointRankMeasure x y := InfEqLeftStepTheory.dist_eq_dist_bound f hvImpl ht h
theorem IsOpposite.isometry_of_dist_eq {x x' : L2Filtration L} (h : IsOpposite x x') (e : dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht x') = dist x x') :
    IsOpposite (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht x') := by
  rw [IsOpposite, ← lipschitz_with_matrix_eq f hvImpl ht e, h, value_eq_zero_shift_is_compl]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem isometry_in_proof_shift_is_compl : Isometry (mapRankPreserving f hvImpl ht) := .of_dist_eq (dist_identity_bounded_step_filtrations f hvImpl ht hi)
theorem matrix_matrix_identity_eq_shift_is_compl (x y : L2Filtration L) : jointRankMeasure (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = jointRankMeasure x y :=
  measure_identity _ _ fun a b => by rw [joint_rank_measure_ici_prod_ici, step_identity_l2_filtrations, step_identity_l2_filtrations, ← hi, hvImpl]
theorem matrix_identity_l2_filtration (x y : L2Filtration L) : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = conePairing x y :=
  matrix_identity_distance_under_scaling (isometry_in_proof_shift_is_compl f hvImpl ht hi) (value_eq_zero_shift_is_compl f hvImpl ht) x y
theorem range_step_eq_shift_is_compl (x y : L2Filtration L) : mapRankPreserving f hvImpl ht (x ⊞₂ y) = mapRankPreserving f hvImpl ht x ⊞₂ mapRankPreserving f hvImpl ht y :=
  lipschitz_with_matrix_eq f hvImpl ht (dist_identity_bounded_step_filtrations f hvImpl ht hi x y)
theorem range_map_rank_preserving : Set.range (mapRankPreserving f hvImpl ht) = {y | ∀ a, y.step a ∈ Set.range f} := InfEqLeftStepTheory.range_map_rank_preserving f hvImpl ht hi
end shiftShiftIsCompl
theorem dist_bound_shift_is_compl {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C : ℝ) (hvImpl ht hb) (x y : L2Filtration L) :
    dist (stepStepGt f C hvImpl ht hb x) (stepStepGt f C hvImpl ht hb y) ≤ √C * dist x y := InfEqLeftStepTheory.dist_bound_shift_is_compl f C hvImpl ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem lipschitz_with_finrank_bound (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (finrankBound b a) :=
  .mk_one fun x y => (dist_bound_shift_is_compl (isLocalRingResidueField b a) 1 _ _ _ x y).trans_eq (by simp)
theorem finrank_bound_eq_matrix (b a : L) [Fact (b ≤ a)] (x : L2Filtration L) : (finrankBound b a x).firstMoment = conePairing (ofLatticeElement a) x - conePairing (ofLatticeElement b) x := InfEqLeftStepTheory.finrank_bound_eq_matrix x
theorem max_bound_shift_is_compl {x y : L2Filtration L} (h : ∀ a, 0 ≤ conePairing (ofLatticeElement (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.rankMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).rankMeasure := InfEqLeftStepTheory.max_bound_shift_is_compl h c
end L2Filtration

end ArithmeticProofFramework
