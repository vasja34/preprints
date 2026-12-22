-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.ConstSubSub
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.ComapSubmoduleIdentity

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace DetFinTwoValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {U : ℕ → M.Sub Unit}

def maximalIdealMembership (U : ℕ → M.Sub Unit) : GradedFamily M := fun e => piSubspace fun j : Fin e => U j

theorem sum_arithmetic_action_le (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (maximalIdealMembership U e).map T ≤ maximalIdealMembership U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iff_equiv_identity _ _).2 fun i => ?_
  have sum : (fun _ : Unit => arithmeticAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [arithmetic_action_eq_sum]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((iff_equiv_identity _ x).1 hx j))

theorem trunc_bound (hU : Monotone U) (q e : ℕ) : (maximalIdealMembership U e).map (trunc K q e) ≤ maximalIdealMembership U q :=
  sum_arithmetic_action_le hU fun _ _ h => ite_eq_right h.ne

theorem matrix_in_proof_exists_ideal_mv_polynomial (hU : Monotone U) : (maximalIdealMembership U).FamIsSaturatedCondition := fun α β e =>
  sum_arithmetic_action_le hU fun i j h => by simp [linearMulMatrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem comap_submodule_identity_exists_ideal_mv_polynomial_saturated_families (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (maximalIdealMembership U (e + 1)).comap (linearMulMatrix α β e) = maximalIdealMembership U e := by
  refine le_antisymm ?_ (comap_submodule_iff.1 (matrix_in_proof_exists_ideal_mv_polynomial hU α β e))
  refine (monotone_setoid _ (comap_submodule_iff.1 (trunc_bound hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * linearMulMatrix α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [support_monomial_eq_succ, trunc]
  rw [comap_eq_v]
  refine comap_submodule_identity_saturated_families (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem comap_submodule_identity_monotone (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    maximalIdealMembership U e = (maximalIdealMembership U q).comap (trunc K q e) := by
  refine le_antisymm (comap_submodule_iff.1 (trunc_bound hU q e)) fun x hx => (iff_equiv_identity _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : arithmeticAction M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [arithmetic_action_eq_sum, trunc, Fin.val_inj]
    simpa only [coeff] using (iff_equiv_identity _ _).1 (submodule_system_iff_arithmetic_action.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (x_mem_sub _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def existsIdealMvPolynomial (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : GradedFamily M := fun e => (maximalIdealMembership U e).map (symPowMatrix g e)

theorem comap_submodule_identity_det_fin_two_val_succ_theory (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    existsIdealMvPolynomial g U e = (maximalIdealMembership U q).comap (matrixFrobenius g q e) := by
  have unit := (matrix_ne_zero_with_bot_homogenize hg e).isUnit
  rw [existsIdealMvPolynomial, comap_submodule_identity (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    comap_submodule_identity_monotone hU hq e, comap_eq_v, matrixFrobenius]

theorem matrix_identity_exists_ideal_mv_polynomial (hg : g.det ≠ 0) (α β : K) (e : ℕ) : linearMulMatrix α β e * symPowMatrix g e = symPowMatrix g (e + 1) *
    linearMulMatrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [ValCastSuccValSuccTheory.add_identity_directed_e]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem h_identity_matrix_identity (hg : g.det ≠ 0) (hU : Monotone U) : (existsIdealMvPolynomial g U).FamIsSaturatedCondition := fun α β e => by
  rw [existsIdealMvPolynomial, existsIdealMvPolynomial, h_identity, matrix_identity_exists_ideal_mv_polynomial hg, ← h_identity]
  exact mono_identity _ (matrix_in_proof_exists_ideal_mv_polynomial hU _ _ e)

theorem comap_submodule_identity_exists_ideal_mv_polynomial (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (existsIdealMvPolynomial g U (e + 1)).comap (linearMulMatrix α β e) = existsIdealMvPolynomial g U e := by
  rw [← comap_submodule_eq_a_app_sub (matrix_ne_zero_with_bot_homogenize hg e) (comap _ _), comap_eq_v, matrix_identity_exists_ideal_mv_polynomial hg, ← comap_eq_v, existsIdealMvPolynomial,
    comap_submodule_eq_a (matrix_ne_zero_with_bot_homogenize hg _), comap_submodule_identity_exists_ideal_mv_polynomial_saturated_families hU _ (div_ne_zero h hg), existsIdealMvPolynomial]

end DetFinTwoValSuccTheory
end BinaryForms
end ArithmeticProofFramework
