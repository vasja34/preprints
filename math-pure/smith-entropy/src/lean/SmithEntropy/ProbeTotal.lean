module

public import SmithEntropy.Readout
public import SmithEntropy.Counts

@[expose] public section
noncomputable section

/-! Two growing scalar flags and one zero row give total index D for every value of the probe. -/

namespace SmithEntropy.Probe

open AddSubgroup SmithEntropy.Flag Layers Gluing
variable {I J G : Type} [AddCommGroup G]
variable (g : Gluing I J G) (m : ℕ)

theorem unit_steps (u : Fin 3 → Prop) {j l : Fin 3} (a : j < 2) (b : l < 2)
    (diff : j ≠ l) (h : ∀ i, u i ↔ i = j) :
    ∏ i, step u (columns m) i = 1 := by
  have first_eq : den u (columns m) 0 = sat u (columns m) 1 := by
    apply le_antisymm (step_le _ _ 0)
    intro x hx
    let y := axisMap (columns m) 0 (x l)
    refine mem_sup.mpr ⟨x-y,?_,y,⟨_,rfl⟩,sub_add_cancel _ _⟩
    change x-y ∈ sat u (columns m) 0
    rw [initial]
    change x ∈ sat u (columns m) 1 at hx
    rw [first m u a b diff h] at hx
    intro z hz
    rw [h] at hz
    fin_cases j <;> fin_cases l <;> simp_all <;> fin_cases z <;>
       simp_all [y,axisMap,vector,columns,mul_comm]
  have next_eq : den u (columns m) 1 = ⊤ := by
    apply top_unique
    intro x _
    let y := axisMap (columns m) 1 (x 2 - m * x l)
    refine mem_sup.mpr ⟨x-y,?_,y,⟨_,rfl⟩,sub_add_cancel _ _⟩
    change x-y ∈ sat u (columns m) 1
    rw [first m u a b diff h]
    fin_cases l <;> simp_all [y,axisMap,vector,columns]
  rw [Fin.prod_univ_two,step,step,first_eq,next_eq,relIndex_top_left,mul_one]
  exact relIndex_self _

theorem grows (u : Fin 3 → Prop) {j : Fin 3} (h : ∀ i, u i ↔ i = j)
    (endp : complete u (columns m)) (i : Fin 2) : active u (columns m) i := by
  have e := count_active _ _ endp
  have k : count u = 1 := by simp [count,h]
  rw [k,count,Fin.sum_univ_two,Fintype.card_fin] at e
  fin_cases i <;> split at e <;> split at e <;> first | assumption | omega

theorem counts : zeros left right = 1 ∧ joints left right (columns m) = 2 := by
  have a := grows m left (j:=0) (fun _ => Iff.rfl) (full m).1
  have b := grows m right (j:=1) (fun _ => Iff.rfl) (full m).2
  refine ⟨?_,?_⟩
  · rw [zeros,count,Fin.sum_univ_three]
    simp [filled,left,right]
  · rw [joints,count,Fin.sum_univ_two]
    simp [both,a,b]

variable [Fintype I] [Fintype J] [Finite G]

theorem two_indices :
    g.jump left right (columns m) 0 * g.jump left right (columns m) 1 = Nat.card G := by
  have e := g.count_formula _ _ _ (full m)
  rw [(counts m).1,(counts m).2,
    unit_steps m left (j:=0) (l:=1) (by decide) (by decide) (by decide) (fun _ => Iff.rfl),
    unit_steps m right (j:=1) (l:=0) (by decide) (by decide) (by decide) (fun _ => Iff.rfl),
    totalIndex,Fin.prod_univ_two,pow_one,one_pow,one_pow,mul_one,mul_one,pow_two] at e
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos e

theorem second_index :
    g.jump left right (columns m) 1 = Nat.card (nsmulAddMonoidHom m : G →+ G).range := by
  have e := two_indices g m
  rw [first_index,killed] at e
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (nsmulAddMonoidHom m : G →+ G).ker))
  rw [e,←index_ker,card_mul_index]

end SmithEntropy.Probe
