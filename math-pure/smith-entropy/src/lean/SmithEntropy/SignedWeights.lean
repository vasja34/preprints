module

public import SmithEntropy.SignedBlocks

@[expose] public section
noncomputable section

/-! Evaluate the same marginals used in the all-list proof, including a determinant smaller than its absolute permanent. -/

namespace SmithEntropy.Examples

open SmithEntropy.Flag Probe Equiv Matching
open scoped Classical

abbrev Perm3 := Perm (Fin 3)

def α : Perm3 := Equiv.swap 0 1
def β : Perm3 := Equiv.swap 1 2
def γ : Perm3 := Equiv.swap 0 2

theorem six_perm : (Finset.univ : Finset Perm3) = {1, α, β, γ, α * β, β * α} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  decide

theorem expand6 (f : Perm3 → ℝ) :
    ∑ σ, f σ = f 1 + (f α + (f β + (f γ + (f (α*β) + f (β*α))))) := by
  rw [six_perm]
  repeat' rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

abbrev X := enumeration 0 finish_left
abbrev Y := enumeration 1 finish_right

theorem masses :
    normalizer (X.block left signed) = 3 ∧ normalizer (Y.block right signed) = 5 := by
  norm_num [normalizer,expand6,mass,Fin.prod_univ_three,X,Y,Order.block,
    enumeration,vector,signed,Pi.single_apply,α,β,γ,Equiv.swap_apply_def]

theorem left_plan : X.plan = !![(0:ℝ),0;1/3,2/3;2/3,1/3] := by
  ext j i
  have e : X.list (i.succ) = .inr i := by fin_cases i <;> rfl
  change X.weight j (.inr i) = _
  rw [← e,X.inside]
  have a : normalizer (X.block (fillAt 0) signed) = 3 := masses.1
  simp only [marginal,prob,a,expand6]
  fin_cases j <;> fin_cases i <;>
    norm_num [mass,Fin.prod_univ_three,X,Order.block,enumeration,vector,signed,
      Pi.single_apply,α,β,γ,Equiv.swap_apply_def]

theorem right_plan : Y.plan = !![(1:ℝ)/5,4/5;0,0;4/5,1/5] := by
  ext j i
  have e : Y.list (i.succ) = .inr i := by fin_cases i <;> rfl
  change Y.weight j (.inr i) = _
  rw [← e,Y.inside]
  have a : normalizer (Y.block (fillAt 1) signed) = 5 := masses.2
  simp only [marginal,prob,a,expand6]
  fin_cases j <;> fin_cases i <;>
    norm_num [mass,Fin.prod_univ_three,Y,Order.block,enumeration,vector,signed,
      Pi.single_apply,α,β,γ,Equiv.swap_apply_def]

theorem signed_plan :
    blend (1/2) X.plan Y.plan = !![(1:ℝ)/10,2/5;1/6,1/3;11/15,4/15] := by
  rw [left_plan,right_plan]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [blend]

end SmithEntropy.Examples
