-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Index

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def submoduleRecursiveSubmodules : {B : ℕ} → (Fin B → S → S → SubmoduleAddMonoidAlgebraFrame) → (S → SubmoduleAddMonoidAlgebraFrame) → S → SubmoduleAddMonoidAlgebraFrame
  | 0, _, v => v
  | _ + 1, matrixRecursiveSubmodules, v => fun s => ∑ s', matrixRecursiveSubmodules 0 s s' * submoduleRecursiveSubmodules (fun c => matrixRecursiveSubmodules c.succ) v s'

lemma submodule_eq_matrix_sum_product_formulas {B : ℕ} (matrixRecursiveSubmodules : Fin (B + 1) → S → S → SubmoduleAddMonoidAlgebraFrame) (v : S → SubmoduleAddMonoidAlgebraFrame) (s : S) :
    submoduleRecursiveSubmodules matrixRecursiveSubmodules v s = ∑ s', matrixRecursiveSubmodules 0 s s' * submoduleRecursiveSubmodules (fun c => matrixRecursiveSubmodules c.succ) v s' := rfl

lemma submodule_eq_matrix_recursive_submodules {B : ℕ} (u : S → SubmoduleAddMonoidAlgebraFrame) (matrixRecursiveSubmodules : Fin (B + 1) → S → S → SubmoduleAddMonoidAlgebraFrame) (v : S → SubmoduleAddMonoidAlgebraFrame) :
    ∑ s, u s * submoduleRecursiveSubmodules matrixRecursiveSubmodules v s = ∑ s', (∑ s, u s * matrixRecursiveSubmodules 0 s s') * submoduleRecursiveSubmodules (fun c => matrixRecursiveSubmodules c.succ) v s' := by
  simp only [submodule_eq_matrix_sum_product_formulas matrixRecursiveSubmodules, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma cons_in_proof_recursive_submodules {n : ℕ} (G : (Fin (n + 1) → S) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma last_eq_submodule {B : ℕ} (u : S → SubmoduleAddMonoidAlgebraFrame) (matrixRecursiveSubmodules : Fin B → S → S → SubmoduleAddMonoidAlgebraFrame) (v : S → SubmoduleAddMonoidAlgebraFrame) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, matrixRecursiveSubmodules c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * submoduleRecursiveSubmodules matrixRecursiveSubmodules v s := by
  induction B generalizing u with
  | zero => rw [cons_in_proof_recursive_submodules]; simp [submoduleRecursiveSubmodules]
  | succ B ih =>
    rw [submodule_eq_matrix_recursive_submodules, ← ih, cons_in_proof_recursive_submodules, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, ← Fin.succ_castSucc]
    ring

lemma submodule_matrix_recursive_submodules {B : ℕ} {matrixRecursiveSubmodules : Fin B → S → S → SubmoduleAddMonoidAlgebraFrame} {v : S → SubmoduleAddMonoidAlgebraFrame} (h : ∀ c s s', CoeffSupportCondition lo hi (matrixRecursiveSubmodules c s s'))
    (hvImpl : ∀ s, CoeffSupportCondition lo hi (v s)) (s : S) : CoeffSupportCondition lo hi (submoduleRecursiveSubmodules matrixRecursiveSubmodules v s) := by
  induction B generalizing s with
  | zero => exact hvImpl s
  | succ B ih => exact CoeffSupportCondition.mpr_in_proof fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma submodule_le_pow_recursive_submodules {B g m : ℕ} {matrixRecursiveSubmodules : Fin B → S → S → SubmoduleAddMonoidAlgebraFrame} {v : S → SubmoduleAddMonoidAlgebraFrame} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', idealEqLog D (matrixRecursiveSubmodules c s s') ≤ 2 ^ m) (hvImpl : ∀ s, idealEqLog D (v s) ≤ 2 ^ m) (s : S) :
    idealEqLog D (submoduleRecursiveSubmodules matrixRecursiveSubmodules v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [submoduleRecursiveSubmodules] using hvImpl s
  | succ B ih =>
    refine (sum_bound_sum_product_formulas _ _).trans ((sum_le_pow_index hS fun s' =>
      mul_le_pow_index (h 0 s s') (ih (fun c => h c.succ) s')).trans (le_of_eq ?_))
    congr 1
    ring

end
end ArithmeticProofFramework.DyadicCycleBound
