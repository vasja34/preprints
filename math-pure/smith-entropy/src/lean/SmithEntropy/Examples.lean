module

public import SmithEntropy.Distinguish
public import SmithEntropy.ThreeLimits
public import SmithEntropy.Witness

@[expose] public section
noncomputable section

/-! Finite boundary checks and the contrasting two-step readings of order four. -/

namespace SmithEntropy.Examples

open Layers Probe

def test (a b : ℕ) := glue (Fin 2) (Fin 2) ![a,b] (by simp)

theorem ranks : cap 1 1 = 16 ∧ cap 1 2 = 45 ∧ cap 2 2 = 256 := by decide

def one (n : ℕ) := glue (Fin 1) (Fin 1) (fun _ : Fin 1 => n) (by simp)

theorem line {n : ℕ} [NeZero n] : (one n).Passes ↔ n ≤ 16 := by
  rw [Gluing.integer_criterion,size_of_group,Fintype.card_fin,ranks.1,Fin.prod_univ_one]

theorem boundary : (one 16).Passes ∧ ¬(one 17).Passes := by
  rw [line,line];decide

local instance ne_left (a b : ℕ) [NeZero a] [NeZero b] (i : Fin 2) : NeZero (![a,b] i) := by
  fin_cases i
  · exact (inferInstance : NeZero a)
  · exact (inferInstance : NeZero b)

theorem same_order : SameTotals (test 4 1) (test 2 2) ∧
    (test 4 1).Passes ∧ (test 2 2).Passes := by
  rw [totals_iff,Gluing.integer_criterion,Gluing.integer_criterion,size_of_group,
    size_of_group,Fin.prod_univ_two,Fin.prod_univ_two,Fintype.card_fin,ranks.2.2]
  decide

theorem different_steps :
    (test 4 1).jump left right (columns 2) 0 = 2 ∧
    (test 4 1).jump left right (columns 2) 1 = 2 ∧
    (test 2 2).jump left right (columns 2) 0 = 4 ∧
    (test 2 2).jump left right (columns 2) 1 = 1 := by
  have a := two_indices (test 4 1) 2
  have b := two_indices (test 2 2) 2
  rw [size_of_group,Fin.prod_univ_two,first_index,split_kernel,Fin.prod_univ_two] at a b
  rw [first_index,first_index,split_kernel,split_kernel,Fin.prod_univ_two,Fin.prod_univ_two]
  norm_num at *
  omega

end SmithEntropy.Examples
