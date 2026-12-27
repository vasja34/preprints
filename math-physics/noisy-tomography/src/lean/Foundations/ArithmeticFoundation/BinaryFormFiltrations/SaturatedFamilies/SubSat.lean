-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.OtherEqOfForallGeIff
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.DirectedE

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}

theorem node_lab_eq {D : Data M k} {D' : Data M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (hR0Impl : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.sections n = D.sections n := by
  have node : ∀ v, freeAlgebraLePow (D'.g (e v)) (lab D' (e v)) n = freeAlgebraLePow (D.g v) (lab D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : lab D' (e v) = lab D v := funext fun j => by
      rw [lab, lab, hz, L2Filtration.nat_abs_eq_step, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, hg_matrix_eq_free_algebra_powers (D.det v) (D'.det _) hc (monotone_lab D v)]
  have free : ∀ w ∉ Set.range e, freeAlgebraLePow (D'.g w) (lab D' w) n = ⊤ := fun w hw =>
    top_identity_free_algebra_powers (D'.det w) (fun j => by rw [lab, h0 w hw, hR0Impl w hw]; exact L2Filtration.const_eq_top_comp_step (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem matrix_identity_sub_sat {D D' : Data M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.sections n = (D.sections n).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [ValCastSuccValSuccTheory.matrix_eq_comap_submodule_directed_e, Data.sections, Data.sections, FiniteMassSubmoduleSystem.comap_i_inf_impl]
  refine iInf_congr fun v => ?_
  rw [← ValCastSuccValSuccTheory.matrix_eq_comap_submodule_directed_e, Sub.h_identity, hg, hz, hR, matrix_identity_with_bot_homogenize]

theorem app_identity_sub_sat {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {D : Data M k} {D' : Data N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.saturatedHullFamily e e' = φ.app _ (D.saturatedHullFamily e e') := by
  have gam : ∀ n, D'.sections n = φ.app _ (D.sections n) := fun n => by
    rw [Data.sections, Data.sections, hφ.app_identity_finite_mass_submodule_system_sub]
    refine iInf_congr fun v => ?_
    rw [φ.app_map, hg, hR, piSubspace, piSubspace, hφ.app_identity_finite_mass_submodule_system_sub]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.app_comap _ _).symm)
  have hAppIdentitySubSat : ∀ n n', D'.generatedSections n n' = φ.app _ (D.generatedSections n n') := fun n n' => by
    rw [Data.generatedSections, Data.generatedSections, hφ.app_i_sup]
    exact iSup_congr fun i => by rw [φ.app_map, gam]
  have range : D'.sumR = D.sumR := by rw [Data.sumR, hR, Data.sumR]
  have dEqMul : D'.vanishingPoly = D.vanishingPoly := by rw [Data.vanishingPoly, hg, hR, Data.vanishingPoly]
  rw [Data.saturatedHullFamily, Data.saturatedHullFamily, φ.app_comap, ← hAppIdentitySubSat, range, dEqMul]

theorem lab_le {f : M.toSubmoduleSystem.subalgebraEnd} {D D' : Data M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).subRealValuedLattice f ≤ (D'.z v).step a) (n : ℕ) : (D.sections n).subRealValuedLattice f ≤ D'.sections n := by
  refine iff_sub_sub_is_compl.2 fun x hx => arithmetic_action_iff_other_eq_of_forall_ge_iff.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := arithmetic_action_iff_other_eq_of_forall_ge_iff.1 hx v
  refine ⟨fun j => f.1 (y j), (iff_equiv_identity _ _).2 fun j => ?_, by rw [hg, arithmetic_action_identity_derivation_intermediate_field_condition]⟩
  rw [lab, hR]
  exact hz v _ ⟨_, (iff_equiv_identity _ _).1 hy j, rfl⟩

def subSat (f : M.toSubmoduleSystem.subalgebraEnd) (𝔟 : SaturatedFamily M) : SaturatedFamily M :=
  ⟨fun e => (𝔟.b e).subKillScalar f, fun α β e h => Sub.ext fun x => by
    rw [submodule_system_iff_arithmetic_action, iff_iff_sub_kill_scalar, iff_iff_sub_kill_scalar, ← 𝔟.sat α β e h, submodule_system_iff_arithmetic_action, arithmetic_action_identity_derivation_intermediate_field_condition]⟩

theorem i_sup_mono_trans_le_le {f : M.toSubmoduleSystem.subalgebraEnd} {𝔟 limValueEqZero : SaturatedFamily M} (h : ∀ e, (𝔟.b e).subRealValuedLattice f ≤ limValueEqZero.b e) (p : K × K) :
    (𝔟.fiber p).subRealValuedLattice f ≤ limValueEqZero.fiber p := by
  rw [SaturatedFamily.fiber, FiniteMassSubmoduleSystem.sub_identity_sub_is_compl]
  exact iSup_mono fun e => (subtype_submodule_eq f _ _).trans_le (Sub.mono_identity _ (h e))

theorem algebra_map_iff_sub_sat (γ : GL (Fin 2) K) {𝔟 limValueEqZero : SaturatedFamily M} : 𝔟.algebra_map_saturated_family γ ≤ limValueEqZero ↔ 𝔟 ≤ limValueEqZero.algebra_map_saturated_family γ⁻¹ :=
  forall_congr' fun e => comap_submodule_iff.trans (by
    change _ ↔ _ ≤ (limValueEqZero.b e).map _
    rw [ValCastSuccValSuccTheory.matrix_eq_comap_submodule_directed_e, inv_inv])

variable [Infinite K]

theorem step_identity_sub_sat {D : Data M k} {D' : Data M k'} {q : ℤ} (hG : ∀ n, D'.sections n = D.sections n)
    (hR : (D'.sumR : ℤ) = D.sumR + q) (a : ℝ) : D'.saturatedFiltration.step (a + q) = D.saturatedFiltration.step a := by
  have idx : D'.sectionCoeffCountAt (a + q) = D.sectionCoeffCountAt a := by
    rw [Data.sectionCoeffCountAt, Data.sectionCoeffCountAt, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.saturatedHull (D'.sectionCoeffCountAt (a + q)) = D.saturatedHull (D.sectionCoeffCountAt a)
  rw [idx, eq_of_forall_ge_iff_eq (hG _)]

theorem algebra_map_identity_sub_sat {D D' : Data M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.saturatedHull e = (D.saturatedHull e).algebra_map_saturated_family γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [algebra_map_iff_sub_sat, iff_le_rfl, iff_le_rfl, matrix_identity_sub_sat γ hg hz hR, comap_submodule_iff]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [ValCastSuccValSuccTheory.matrix_eq_comap_submodule_directed_e, inv_inv]

theorem l_le_sub_sat_le {f : M.toSubmoduleSystem.subalgebraEnd} {D D' : Data M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).subRealValuedLattice f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.saturatedHullFamily e e').subRealValuedLattice f ≤ D'.saturatedHullFamily e e' :=
  (galois_connection_sub f).l_le (D.is_saturated_bound (𝔟 := subSat f (D'.saturatedHull e))
    ((galois_connection_sub f).le_u ((lab_le hg hR hz e).trans (D'.le_rfl_monotone_le le_rfl))) e')

theorem step_bound_in_proof_sub_sat {f : M.toSubmoduleSystem.subalgebraEnd} {D D' : Data M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).subRealValuedLattice f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.saturatedFiltration.step a).b e).subRealValuedLattice f ≤ (D'.saturatedFiltration.step a).b e := by
  obtain ⟨R, h, h'⟩ := exists_max_int D D'
  rw [← data_eq_step D R h, ← data_eq_step D' R h']
  exact l_le_sub_sat_le (D := dataOtherEqOfForallGeIff D R h) (D' := dataOtherEqOfForallGeIff D' R h') hg rfl hz _ e

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
