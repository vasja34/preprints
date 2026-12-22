module

public import Borrowing.Ordered
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Complete unused mass by a product of the row and column deficits. -/
noncomputable section
namespace Borrowing
open Finset
variable {ι : Type*} [Fintype ι] (T : ι → ι → ℝ)

def rowGap (i : ι) := 1 - ∑ j, T i j
def colGap (j : ι) := 1 - ∑ i, T i j
def deficits := ∑ i, rowGap T i
def completed (i j : ι) := T i j + rowGap T i * colGap T j / deficits T

theorem deficits_eq : ∑ j, colGap T j = deficits T := by
  simp only [deficits,rowGap,colGap,sum_sub_distrib]
  rw [sum_comm (f:=fun j i => T i j)]

variable {T}
theorem completion (h : Admissible T) :
    (∀ i j, T i j ≤ completed T i j) ∧
    (∀ i, ∑ j, completed T i j = 1) ∧ (∀ j, ∑ i, completed T i j = 1) := by
  have ha : ∀ i, 0 ≤ rowGap T i := fun i => sub_nonneg.mpr (h.2.1 i)
  have hb : ∀ j, 0 ≤ colGap T j := fun j => sub_nonneg.mpr (h.2.2 j)
  have hn : 0 ≤ deficits T := sum_nonneg fun i _ => ha i
  have hu (i) : rowGap T i ≤ deficits T :=
    single_le_sum (f:=rowGap T) (fun i _ => ha i) (mem_univ i)
  have hv (j) : colGap T j ≤ deficits T := by
    rw [← deficits_eq]
    exact single_le_sum (f:=colGap T) (fun j _ => hb j) (mem_univ j)
  refine ⟨fun i j => le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (ha i) (hb j)) hn),?_,?_⟩
  · intro i
    simp only [completed,sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum,deficits_eq]
    rcases hn.eq_or_lt with hz|hp
    · rw [← hz,inv_zero,mul_zero,add_zero]
      linarith only [hz,ha i,hu i,show rowGap T i = 1-∑ j, T i j from rfl]
    rw [mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,rowGap]
    ring
  intro j
  simp only [completed,sum_add_distrib,div_eq_mul_inv,← sum_mul]
  rw [show ∑ i, rowGap T i = deficits T from rfl]
  rcases hn.eq_or_lt with hz|hp
  · rw [← hz,inv_zero,mul_zero,add_zero]
    linarith only [hz,hb j,hv j,show colGap T j = 1-∑ i, T i j from rfl]
  rw [mul_comm (deficits T),mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,colGap]
  ring

def smallTable (i j : Fin 2) := if i = j then (1:ℝ)/2 else if i = 0 then 1/4 else 0

theorem small_table :
    Admissible smallTable ∧ deficits smallTable = 3/4 ∧
      ∀ i j, completed smallTable i j = if i = j then 2/3 else 1/3 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [smallTable]
  · intro i
    fin_cases i <;> norm_num [smallTable,Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [smallTable,Fin.sum_univ_two]
  · norm_num [smallTable,deficits,rowGap,Fin.sum_univ_two]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [completed,smallTable,deficits,rowGap,colGap,Fin.sum_univ_two]

end Borrowing
