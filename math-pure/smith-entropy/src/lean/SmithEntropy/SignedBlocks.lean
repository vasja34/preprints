module

public import SmithEntropy.Signed

@[expose] public section
noncomputable section

/-! The two complete blocks use the original unit columns and both signed pivots. -/

namespace SmithEntropy.Examples

open SmithEntropy.Flag Probe Layers
open scoped Classical

def fillAt (j : Fin 3) : Fin 3 → Prop := fun i => i = j

theorem signed_gains (j : Fin 3) (done : complete (fillAt j) signed)
    (i : Fin 2) : active (fillAt j) signed i := by
  have e := count_active _ _ done
  have k : count (fillAt j) = 1 := by fin_cases j <;> simp [count,fillAt,Fin.sum_univ_three]
  rw [k,count,Fin.sum_univ_two,Fintype.card_fin] at e
  fin_cases i <;> split at e <;> split at e <;> first | assumption | omega

def enumeration (j : Fin 3) (done : complete (fillAt j) signed) : Order (fillAt j) signed where
  list := ![.inl j,.inr 0,.inr 1]
  inj := by intro i k;fin_cases i <;> fin_cases k <;> simp
  all := by
    ext i
    simp only [Set.mem_range,Fin.exists_fin_succ,Fin.exists_fin_zero]
    rcases i with i|i
    · simp [chosen,fillAt,eq_comm]
    · fin_cases i <;> simp [chosen,signed_gains j done]

theorem finish_left : complete left signed :=
  signed_full left (j:=0) (l:=1) (by decide) (by decide) (by decide) (fun _ => Iff.rfl)

theorem finish_right : complete right signed :=
  signed_full right (j:=1) (l:=0) (by decide) (by decide) (by decide) (fun _ => Iff.rfl)

theorem both_three :
    ((enumeration 0 finish_left).block left signed).det.natAbs = 3 ∧
    ((enumeration 1 finish_right).block right signed).det.natAbs = 3 := by
  norm_num [Order.block,enumeration,vector,signed,Matrix.det_fin_three,Pi.single_apply]

theorem signed_product {G : Type} [AddCommGroup G] [Finite G] (g : Gluing (Fin 2) (Fin 2) G)
    (h : Nat.card G = 4) :
    g.jump left right signed 0 * g.jump left right signed 1 = 324 := by
  have e := g.product_identity left right signed ⟨finish_left,finish_right⟩
    (enumeration 0 finish_left) (enumeration 1 finish_right)
  have a : ∀ i, active left signed i := signed_gains 0 finish_left
  have b : ∀ i, active right signed i := signed_gains 1 finish_right
  have t : joints left right signed = 2 := by simp [joints,count,both,a,b]
  rw [h,t,(counts 2).1,both_three.1,both_three.2,Gluing.totalIndex,Fin.prod_univ_two,
    Fintype.card_fin] at e
  norm_num at e
  omega

attribute [local instance] ne_left

theorem signed_jumps :
    (test 4 1).jump left right signed 0 = 2 ∧
    (test 4 1).jump left right signed 1 = 162 ∧
    (test 2 2).jump left right signed 0 = 4 ∧
    (test 2 2).jump left right signed 1 = 81 := by
  have a := signed_product (test 4 1) (by rw [size_of_group,Fin.prod_univ_two];decide)
  have b := signed_product (test 2 2) (by rw [size_of_group,Fin.prod_univ_two];decide)
  have h (G : Type) [AddCommGroup G] (g : Gluing (Fin 2) (Fin 2) G) :
      g.jump left right signed 0 = g.jump left right (columns 2) 0 :=
    (same_first g).trans (first_index g 2).symm
  rw [h,different_steps.1] at a
  rw [h,different_steps.2.2.1] at b
  rw [h,h _ (test 2 2),different_steps.1,different_steps.2.2.1]
  omega

end SmithEntropy.Examples
