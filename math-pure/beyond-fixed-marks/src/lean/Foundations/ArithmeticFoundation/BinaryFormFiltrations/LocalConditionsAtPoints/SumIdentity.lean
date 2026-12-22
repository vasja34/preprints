-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SubSat
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.NatAbsLeStep
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import ArithmeticFoundation.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem step_identity_local_conditions_at_points {k' : ℕ} (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.saturatedFiltration.step (a + (∑ v, q v : ℤ)) = D.saturatedFiltration.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have hR0Impl : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, IsIntegerStepWithin (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have is_integral_iff : ∀ w, IsIntegerStepWithin (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).nat_abs_in_proof (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, hR0Impl w hw]
      exact IsIntegerStepWithin.aeval_iff
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' hR0Impl fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← SubSatTheory.data_eq_step D R int, ← SubSatTheory.data_eq_step D' R' is_integral_iff]
  exact SubSatTheory.step_identity_sub_sat (SubSatTheory.node_lab_eq (D := SubSatTheory.dataOtherEqOfForallGeIff D R int) (D' := SubSatTheory.dataOtherEqOfForallGeIff D' R' is_integral_iff) hg hz h0 hR hR0Impl) sum a
theorem nat_abs_identity_sum_identity {k' : ℕ} (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.saturatedFiltration.fiber (c • p) = (D.saturatedFiltration.fiber p).shift (∑ v, q v : ℤ) := by
  refine L2Filtration.ext (funext fun a => ?_)
  change (D'.saturatedFiltration.step a).fiber (c • p) = (D.saturatedFiltration.step (a - (∑ v, q v : ℤ))).fiber p
  rw [SaturatedFamily.matrix_matrix_identity_eq _ p hc, ← BinaryForms.step_identity_local_conditions_at_points D D' e q hg hz h0, sub_add_cancel]
theorem step_bound_in_proof_sum_identity (D D' : Data M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.saturatedFiltration.step a ≤ D'.saturatedFiltration.step a := fun e => by
  simpa only [SubmoduleSystem.Sub.a_identity_kill_scalar] using
    SubSatTheory.step_bound_in_proof_sub_sat (f := 1) hg.symm (fun v b => (SubmoduleSystem.Sub.a_identity_kill_scalar _).trans_le (hz v b)) a e
theorem step_identity_sum_identity (D D' : Data M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.saturatedFiltration.step a = (D.saturatedFiltration.step a).algebra_map_saturated_family γ := by
  have int : ∀ v, IsIntegerStepWithin (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← SubSatTheory.data_eq_step D' D.R int]
  exact SubSatTheory.algebra_map_identity_sub_sat (D' := SubSatTheory.dataOtherEqOfForallGeIff D' D.R int) γ hg hz rfl _
theorem add_identity_sum_identity (D D' : Data M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.saturatedFiltration.fiber p = D.saturatedFiltration.fiber (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  L2Filtration.ext (funext fun a => (congrArg (SaturatedFamily.fiber · p)
    (step_identity_sum_identity D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (SaturatedFamily.algebra_map_eq_add _ _ p))
theorem app_data_sum_identity {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (D : Data M k) (D' : Data N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteMassSubmoduleSystem.mapFiltration φ hφ (D.z v)) (a : ℝ) :
    D'.saturatedFiltration.step a = (D.saturatedFiltration.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := SubSatTheory.exists_max_int D D'
  rw [← SubSatTheory.data_eq_step D R h, ← SubSatTheory.data_eq_step D' R h']
  exact SaturatedFamily.ext (funext (SubSatTheory.app_identity_sub_sat (fun ι _ => app_i_sup_congr φ hφ ι) (D := SubSatTheory.dataOtherEqOfForallGeIff D R h) (D' := SubSatTheory.dataOtherEqOfForallGeIff D' R h') hg
    (fun v b => congrArg (L2Filtration.step · b) (hz v)) rfl _))
theorem app_data {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (D : Data M k) (D' : Data N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteMassSubmoduleSystem.mapFiltration φ hφ (D.z v)) (p : K × K) :
    D'.saturatedFiltration.fiber p = FiniteMassSubmoduleSystem.mapFiltration φ hφ (D.saturatedFiltration.fiber p) :=
  L2Filtration.ext (funext fun a => (congrArg (SaturatedFamily.fiber · p) (app_data_sum_identity φ hφ D D' hg hz a)).trans (SaturatedFamily.app_identity_saturated_families _ φ hφ p))
theorem data_identity_data_le {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.mapFiltration (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radius (D.saturatedFiltration.fiber p) ≤ radius (D'.saturatedFiltration.fiber p') := by
  obtain ⟨R, h, h'⟩ := SubSatTheory.exists_max_int D D'
  rw [← SubSatTheory.data_identity_other_eq_of_forall_ge_iff D R h, ← SubSatTheory.data_identity_other_eq_of_forall_ge_iff D' R h']
  set D₁ := SubSatTheory.dataOtherEqOfForallGeIff D R h
  set D₁' := SubSatTheory.dataOtherEqOfForallGeIff D' R h'
  have range : D₁'.sumR = D₁.sumR := rfl
  have meanInProof : ∑ v, (D₁'.z v).firstMoment = ∑ v, (D₁.z v).firstMoment :=
    Finset.sum_congr rfl fun v _ => (congrArg L2Filtration.firstMoment (hz v)).trans (d.matrix_eq_finite_mass_systems _)
  have add_bound_le_mul_of_pos_left := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.sumR)) =>
    (d.rank_app _ _).ge.trans (FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (le_i_inf_sub_le d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.range_eq_sum hp, ← range, D₁'.range_eq_sum hp', meanInProof, d.mass_eq] at add_bound_le_mul_of_pos_left
  exact (sq_le_sq₀ (value_nonneg _) (value_nonneg _)).1 (by linarith)
theorem step_distinct (D : Data M k) (f : M.toSubmoduleSystem.subalgebraEnd) (hf : ∀ v a, ((D.z v).step a).subRealValuedLattice f ≤ (D.z v).step a) :
    (∀ e, (D.sections e).subRealValuedLattice f ≤ D.sections e) ∧ (∀ e e', (D.saturatedHullFamily e e').subRealValuedLattice f ≤ D.saturatedHullFamily e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.saturatedFiltration.fiber p).step a).subRealValuedLattice f ≤ (D.saturatedFiltration.fiber p).step a :=
  ⟨SubSatTheory.lab_le rfl rfl hf, SubSatTheory.l_le_sub_sat_le rfl rfl hf, fun p _ a => SubSatTheory.i_sup_mono_trans_le_le (SubSatTheory.step_bound_in_proof_sub_sat rfl hf a) p⟩
theorem word_submodule_system (n n' : M.F) (hn : L2Filtration.IsOpposite n n') (D : Data M k) (hk : ∀ v, L2Filtration.PairingsCancelOnSteps n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : L2Filtration.PairingsCancelOnSteps n n' (D.saturatedFiltration.fiber p) := fun a => by
  have word : SubmoduleSystem.GeneratedBy {U | L2Filtration.PairingsCancelAt n n' U} Unit ((D.saturatedFiltration.fiber p).step a) := by
    rw [D.step_identity_value_eq_zero, D.is_saturated_identity _ hp]
    exact (D.submodule_system_saturated_hull (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [FiniteMassSubmoduleSystem.x_identity_gen_x_identity] using FiniteMassSubmoduleSystem.gen_x_identity hn (fun _ hU => hU) word
theorem sum_identity_local_conditions_at_points (c : TopIntSmulSubData M) (D D' : Data M k) (hg : D'.g = D.g)
    (hk : ∀ v, L2Filtration.PairingsCancelOnSteps c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.saturatedFiltration.fiber p = D.saturatedFiltration.fiber p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, support_identity, total, evalDistinct, steps, -, comapBound⟩ := c.icc_iff
  refine (L2Filtration.z_identity_sq_eq_sq_value_nonneg_le (SubSatTheory.step_bound_in_proof_nat_abs_le_step support_identity total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let TrdegOverCondition : Data M k :=
      { D with z := fun v => (D.z v).shift (a v * m : ℤ), R := _, int := fun v => (D.int v).nat_abs_in_proof _ }
    have shift := step_identity_local_conditions_at_points D TrdegOverCondition (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.saturatedFiltration.step b).fiber p).subRealValuedLattice (π m) ≤ _
    rw [← shift]
    refine SubSatTheory.i_sup_mono_trans_le_le (SubSatTheory.step_bound_in_proof_sub_sat (D := TrdegOverCondition) hg (fun v b' => ?_) _) p
    rw [hz]
    exact SubSatTheory.nat_abs_le_step evalDistinct (fun b'' => (comapBound _).1 (hk v b'')) (a v) m b'
  · simp only [D.sum_identity_value_eq_zero hp, D'.sum_identity_value_eq_zero hp, hz, L2Filtration.add_identity, L2Filtration.mul_identity_matrix_identity, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end BinaryForms
end ArithmeticProofFramework
