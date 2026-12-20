-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.FreeAlgebraPowers
import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}

def lab (D : Data M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem monotone_lab (D : Data M k) (v : Fin k) : Monotone (lab D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem arithmetic_action_iff_other_eq_of_forall_ge_iff {D : Data M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.sections e).1 ↔ ∀ v, x ∈ (freeAlgebraLePow (D.g v) (lab D v) e).1 := FiniteMassSubmoduleSystem.iff_i_inf_le_of_finite

def dataOtherEqOfForallGeIff (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStepWithin (D.z v) (R v)) : Data M k := { D with R := R, int := h }

theorem d_identity_other_eq_of_forall_ge_iff {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem exists_max_int {N : FiniteMassSubmoduleSystem.{0} K} (D : Data M k) (D' : Data N k) :
    ∃ R : Fin k → ℕ, (∀ v, IsIntegerStepWithin (D.z v) (R v)) ∧ ∀ v, IsIntegerStepWithin (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem add_identity_other_eq_of_forall_ge_iff {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (hvImpl : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.sections (e + 1) = (D.sections e).map (linearMulMatrix (D.g v 0 0) (D.g v 0 1) e) := by
  have node : freeAlgebraLePow (D'.g v) (lab D' v) (e + 1) =
      (freeAlgebraLePow (D.g v) (lab D v) e).map (linearMulMatrix (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine add_identity_free_algebra_powers ?_ (fun j => ?_) e
    · simpa [lab, hz, hvImpl] using (D.int v).2.2
    · simp [lab, hz, hvImpl]
  have other : ∀ w ≠ v, (freeAlgebraLePow (D'.g w) (lab D' w) (e + 1)).comap (linearMulMatrix (D.g v 0 0) (D.g v 0 1) e) =
      freeAlgebraLePow (D.g w) (lab D w) e := fun w h => by
    have : lab D' w = lab D w := funext fun j => by rw [lab, lab, hz, hw w h]
    rw [hg, this, comap_submodule_identity_free_algebra_powers (D.det w) (D.pairwise_point_ne h) (monotone_lab D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (arithmetic_action_iff_other_eq_of_forall_ge_iff.1 hx v)
    refine ⟨y, arithmetic_action_iff_other_eq_of_forall_ge_iff.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (arithmetic_action_iff_other_eq_of_forall_ge_iff.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine arithmetic_action_iff_other_eq_of_forall_ge_iff.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, arithmetic_action_iff_other_eq_of_forall_ge_iff.1 hy w, rfl⟩, (other w h).ge (arithmetic_action_iff_other_eq_of_forall_ge_iff.1 hy w)]

variable [Infinite K]

theorem iff_le_rfl {D : Data M k} {e : ℕ} {𝔟 : SaturatedFamily M} : D.saturatedHull e ≤ 𝔟 ↔ D.sections e ≤ 𝔟.b e :=
  ⟨fun h => (D.le_rfl_monotone_le le_rfl).trans (h e), D.is_saturated_bound⟩

theorem eq_of_forall_ge_iff_eq {D : Data M k} {D' : Data M k'} {e : ℕ} (h : D'.sections e = D.sections e) : D'.saturatedHull e = D.saturatedHull e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [iff_le_rfl, iff_le_rfl, h]

private theorem step_identity_other_eq_of_forall_ge_iff {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (hvImpl : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.sumR = D.sumR + 1) (a : ℝ) :
    D'.saturatedFiltration.step a = D.saturatedFiltration.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.saturatedHull (D'.sectionCoeffCountAt a) = D.saturatedHull (D.sectionCoeffCountAt a)
  obtain h | ⟨h, h'⟩ : D'.sectionCoeffCountAt a = D.sectionCoeffCountAt a + 1 ∨ D'.sectionCoeffCountAt a = 0 ∧ D.sectionCoeffCountAt a = 0 := by
    simp only [Data.sectionCoeffCountAt, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, iff_le_rfl, iff_le_rfl, add_identity_other_eq_of_forall_ge_iff hg hz hvImpl hw, comap_submodule_iff, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact eq_of_forall_ge_iff_eq (Sub.s_identity_lattice_systems_and_degrees _ _)

private theorem step_identity_private {D' : Data M k} (a : ℝ) (n : ℕ) : ∀ D : Data M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.sumR = D.sumR + n → D'.saturatedFiltration.step a = D.saturatedFiltration.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [d_identity_other_eq_of_forall_ge_iff hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, hvImpl⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := dataOtherEqOfForallGeIff D _ fun w => (D.int w).mono (up w)
    have sum : D₁.sumR = D.sumR + 1 := by simp [D₁, dataOtherEqOfForallGeIff, Data.sumR, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (step_identity_other_eq_of_forall_ge_iff (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, dataOtherEqOfForallGeIff]) (fun w h => by simp [D₁, dataOtherEqOfForallGeIff, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, dataOtherEqOfForallGeIff] using hvImpl
    · simpa [D₁, dataOtherEqOfForallGeIff, h] using le w

theorem data_eq_step (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStepWithin (D.z v) (R v)) (a : ℝ) :
    (dataOtherEqOfForallGeIff D R h).saturatedFiltration.step a = D.saturatedFiltration.step a := by
  have up : ∀ {D D' : Data M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.saturatedFiltration.step a = D.saturatedFiltration.step a :=
    fun hg hz le => step_identity_private a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, IsIntegerStepWithin (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := dataOtherEqOfForallGeIff D _ int) (D := dataOtherEqOfForallGeIff D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem data_identity_other_eq_of_forall_ge_iff (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStepWithin (D.z v) (R v)) (p : K × K) :
    (dataOtherEqOfForallGeIff D R h).saturatedFiltration.fiber p = D.saturatedFiltration.fiber p :=
  L2Filtration.ext (funext fun a => congrArg (SaturatedFamily.fiber · p) (data_eq_step D R h a))

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
