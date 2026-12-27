module

public import SmithEntropy.AllChains

@[expose] public section
noncomputable section

/-! The single diagonal column forces both the transport and the index. -/

namespace SmithEntropy.Diagonal

open AddSubgroup Function SmithEntropy.Flag Real
open scoped Classical

def axis (b j : Bool) := j = b
def ones : Matrix Bool (Fin 1) ℤ := Matrix.of fun _ _ => 1
def marks (t : ℝ) (j : Bool) := if j then 1-t else t

theorem filled_up (b : Bool) : complete (axis b) ones := by
  apply top_unique
  intro x _
  have a : col ones (.inl b) ∈ space (axis b) ones 1 :=
    Submodule.subset_span ⟨.inl b,rfl,rfl⟩
  have c : col ones (.inr 0) ∈ space (axis b) ones 1 :=
    Submodule.subset_span ⟨.inr 0,show (0 : Fin 1).val < 1 by decide,rfl⟩
  have eq : x = (x b - x (!b)) • col ones (.inl b) +
       x (!b) • col ones (.inr 0) := by
    rw [Flag.axis]
    ext j
    cases b <;> cases j <;> simp [col,rat,vector,ones]
  rw [eq]
  exact add_mem (Submodule.smul_mem _ _ a) (Submodule.smul_mem _ _ c)

theorem strict (b : Bool) : active (axis b) ones 0 := by
  have e := count_active (axis b) ones (filled_up b)
  by_contra h
  have z : count (active (axis b) ones) = 0 := by
    unfold count
    rw [Fin.sum_univ_one,ite_eq_right h]
  rw [z] at e
  cases b <;> simp [count,axis] at e

theorem index_one (b : Bool) : ∏ i, step (axis b) ones i = 1 := by
  have e : den (axis b) ones 0 = ⊤ := by
    apply top_unique
    intro x _
    let y := axisMap ones 0 (x (!b))
    refine mem_sup.mpr ⟨x-y,?_,y,⟨_,rfl⟩,sub_add_cancel _ _⟩
    change x - y ∈ sat (axis b) ones 0
    rw [initial]
    intro j h
    cases b <;> cases j <;> simp_all [axis, y,axisMap,vector,ones]
  simp [step,e]

theorem no_zeros : zeros (axis false) (axis true) = 0 := by
  simp [zeros,filled,count,axis]

theorem two_rows : sideRows (axis false) (axis true) = 2 := by
  simp [sideRows,onlyL,onlyR,count,axis]

theorem one_joint : joints (axis false) (axis true) ones = 1 := by
  simp [joints,count,both,strict]

theorem full : Full (axis false) (axis true) ones := ⟨filled_up _,filled_up _⟩

theorem d_eq (t : ℝ) : input (axis false) (axis true) t = marks t := by
  ext j;cases j <;> simp [input,axis,marks]

theorem forced {t : ℝ} {T : Matrix Bool (Fin 1) ℝ}
    (rows : ∀ j, ∑ i, T j i = 1 - marks t j) :
    price ones (marks t) T = 2 * binEntropy t := by
  have e (j : Bool) : T j 0 = 1 - marks t j := by simpa using rows j
  simp [price,bill,term,ones,e,marks,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

variable {I J G : Type} [AddCommGroup G] [Finite G]
variable [Fintype I] [Fintype J] (g : Gluing I J G)

theorem order : g.totalIndex (axis false) (axis true) ones = Nat.card G := by
  have e := g.count_formula _ _ _ full
  rw [no_zeros,one_joint,index_one,index_one] at e
  simpa using e

end SmithEntropy.Diagonal
