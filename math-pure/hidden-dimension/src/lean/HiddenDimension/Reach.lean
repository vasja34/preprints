module

public import HiddenDimension.Mass

@[expose] public section

namespace LastCut
open Finset
variable {n : ℕ} {x : Grid n}

noncomputable def budget (x : Grid n) (i : Level n) : ℝ :=
  x (Fin.last n) (Fin.last n) - ∑ j, if i < j then jumps x j else 0

theorem budget_step (x : Grid n) (i : Fin n) :
    budget x i.castSucc = budget x i.succ - jumps x i.succ := by
  unfold budget
  rw [sub_sub]
  conv_rhs => rhs; rhs; rw [← Fintype.sum_ite_eq i.succ (jumps x)]
  rw [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases e : i.succ = j
  · subst j; simp
  · rw [ite_eq_right e,add_zero]
    have k : i.castSucc < j ↔ i.succ < j := by
      have ne : i.succ.val ≠ j.val := fun h => e (Fin.ext h)
      rw [Fin.val_succ] at ne
      rw [Fin.lt_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc]
      omega
    simp only [k]

theorem Frame.remaining (f : Frame x) (i : Level n) :
    height x + jumps x i ≤ budget x i := by
  have h : (∑ j, if i < j then jumps x j else 0) + jumps x i ≤ ∑ j, jumps x j := by
    conv_lhs => rhs; rw [← Fintype.sum_ite_eq i (jumps x)]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rcases lt_trichotomy i j with a|a|a
    · simp [a,a.ne]
    · subst j; simp
    · simp [a.not_gt,a.ne',f.jumps_pos]
  unfold height budget
  linarith

theorem Flow.room (f : Flow x) (i : Level n) :
    budget x i ≤ slots x i ∧ (i ≠ Fin.last n → 2 * budget x i ≤ slots x i) := by
  induction i using Fin.reverseInduction with
  | last =>
    have e (j : Level n) : ¬Fin.last n < j := not_lt.mpr (Fin.le_last j)
    simp [slots,f.last_row,budget,e]
    linarith
  | cast k ih =>
    have v := ih.1
    rw [f.split] at v
    have h : 2 * budget x k.castSucc ≤ slots x k.castSucc := by
      rw [budget_step]
      have sn : k.succ ≠ k.castSucc := (show k.castSucc < k.succ from Fin.castSucc_lt_succ).ne'
      linarith [f.two_slots _ _ sn]
    have q : x k.castSucc k.castSucc ≤ row x k.castSucc := f.row_ge _ _
    have p : 0 ≤ slots x k.castSucc := by unfold slots; linarith [f.row_pos k.castSucc]
    exact ⟨by linarith, fun _ => h⟩

theorem Flow.adjacent (f : Flow x) (i : Fin n) :
    height x ≤ x i.castSucc i.succ ∧
    (i.succ ≠ Fin.last n → 2 * height x + jumps x i.succ ≤ x i.castSucc i.succ) := by
  have h := f.room i.succ
  have u := f.remaining i.succ
  rw [f.split] at h
  exact ⟨by linarith [h.1],fun ne => by linarith [h.2 ne]⟩

theorem Flow.exists_root (f : Flow x)
    (ne : x ≠ 0) : ∃ i, 0 < x i i := by
  let a := univ.filter fun i : Level n => 0 < row x i
  have h : a.Nonempty := by
    by_contra v
    apply ne
    funext i j
    exact le_antisymm (le_of_not_gt fun w =>
      v ⟨i,mem_filter.mpr ⟨mem_univ _, w.trans_le (f.row_ge i j)⟩⟩) (f.pos i j)
  let i := a.max' h
  have hi : 0 < row x i := (mem_filter.mp (max'_mem a h)).2
  refine ⟨i,?_⟩
  by_contra! u
  have he : row x i = 0 := by
    apply sum_eq_zero
    intro j _
    rcases lt_trichotomy j i with p|p|p
    · exact f.low i j p
    · subst j; exact le_antisymm u (f.pos _ _)
    · apply le_antisymm _ (f.pos _ _)
      by_contra! w
      have k : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) p).ne'
      have v := single_le_sum (f := fun k => x k j) (fun k _ => f.pos k j) (mem_univ i)
      rw [f.bal _ k] at v
      have hj : j ∈ a := mem_filter.mpr ⟨mem_univ _,by linarith⟩
      exact p.not_ge (le_max' a j hj)
  exact hi.ne' he

theorem Frame.has_jump (f : Frame x) (d : Level n) (p : 0 < jumps x d) :
    ∃ i, i.val + 1 < d.val ∧ 0 < x i d := by
  by_contra! h
  have z : jumps x d = 0 := by
    apply sum_eq_zero
    intro i _
    split
    · rename_i q
      exact le_antisymm (h i q) (f.pos _ _)
    · rfl
  exact p.ne' z

theorem no_first_jump (x : Grid n) : jumps x 0 = 0 := by simp [jumps]

end LastCut
