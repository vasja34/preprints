-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.DirectedE
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.ComapSubmoduleIdentity

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def freeAlgebraLePow (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (piSubspace fun j : Fin e => X j).map (symPowMatrix g e)

theorem matrix_eq_comap_submodule (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix g e) = A.comap (symPowMatrix g⁻¹ e) :=
  comap_submodule_identity (by rw [← matrix_identity_with_bot_homogenize, Matrix.nonsing_inv_mul g hg.isUnit, matrix_eq_one_with_bot_homogenize])
    (by rw [← matrix_identity_with_bot_homogenize, Matrix.mul_nonsing_inv g hg.isUnit, matrix_eq_one_with_bot_homogenize]) A

theorem top_identity_free_algebra_powers (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : freeAlgebraLePow g X e = ⊤ := by
  simp only [freeAlgebraLePow, hX, sub_eq_top, matrix_eq_comap_submodule hg, comap_top_subspace]

private theorem matrix_eq_zero_free_algebra_powers {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    symPowMatrix u e i j = 0 := by
  rw [symPowMatrix, rowPolynomial, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem matrix_nonsing_inv_mul_cancel_right_le_free_algebra_powers (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    freeAlgebraLePow g' X e ≤ freeAlgebraLePow g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [freeAlgebraLePow, eq, matrix_identity_with_bot_homogenize, ← Sub.h_identity]
  exact Sub.mono_identity _ (arithmetic_action_submodule_le (fun _ _ hij => hX hij) fun _ _ => matrix_eq_zero_free_algebra_powers hu)

theorem hg_matrix_eq_free_algebra_powers (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    freeAlgebraLePow g' X e = freeAlgebraLePow g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (matrix_nonsing_inv_mul_cancel_right_le_free_algebra_powers hg h hX e) (matrix_nonsing_inv_mul_cancel_right_le_free_algebra_powers hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem arithmetic_action_eq_cons {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (linearMulMatrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [arithmetic_action_eq_sum, linearMulMatrix, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem arithmetic_action_eq_snoc {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (linearMulMatrix (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [arithmetic_action_eq_sum, linearMulMatrix, fun j : Fin e => j.2.ne']
  · simp [arithmetic_action_eq_sum, linearMulMatrix, Fin.val_inj]

private theorem add_identity_free_algebra_le_pow (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (piSubspace fun j : Fin (e + 1) => X' j) = (piSubspace fun j : Fin e => X j).map (linearMulMatrix 1 0 e) := by
  refine Sub.ext fun x => (iff_equiv_identity _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.spec_iff_top, iff_equiv_identity, arithmetic_action_eq_cons, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem comap_submodule_identity_unit (X : ℕ → M.Sub Unit) (e : ℕ) :
    (piSubspace fun j : Fin (e + 1) => X j).comap (linearMulMatrix 0 1 e) = piSubspace fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.submodule_system_iff_arithmetic_action, iff_equiv_identity, arithmetic_action_eq_snoc, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem add_identity_free_algebra_powers (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    freeAlgebraLePow g X' (e + 1) = (freeAlgebraLePow g X e).map (linearMulMatrix (g 0 0) (g 0 1) e) := by
  rw [freeAlgebraLePow, freeAlgebraLePow, add_identity_free_algebra_le_pow h₀ h, Sub.h_identity, Sub.h_identity, ValCastSuccValSuccTheory.add_identity_directed_e]
  simp

private theorem comap_submodule_identity_free_algebra_powers_saturated_families (hg : g.det ≠ 0) (e : ℕ) :
    (freeAlgebraLePow g X (e + 1)).comap (linearMulMatrix (g 1 0) (g 1 1) e) = freeAlgebraLePow g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [freeAlgebraLePow, freeAlgebraLePow, matrix_eq_comap_submodule hg, matrix_eq_comap_submodule hg, comap_eq_v, ValCastSuccValSuccTheory.add_identity_directed_e, inv, inv,
    ← comap_eq_v, ← comap_submodule_identity_unit X e]
  simp

theorem comap_submodule_identity_free_algebra_powers (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (freeAlgebraLePow g X (e + 1)).comap (linearMulMatrix α β e) = freeAlgebraLePow g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← hg_matrix_eq_free_algebra_powers hg det row hX, ← hg_matrix_eq_free_algebra_powers hg det row hX]
  exact comap_submodule_identity_free_algebra_powers_saturated_families det e

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
