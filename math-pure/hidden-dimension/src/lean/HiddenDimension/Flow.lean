module

public import HiddenDimension.Three

@[expose] public section

namespace LastCut
open Finset

abbrev Level (n : ℕ) := Fin (n+1)
abbrev Grid (n : ℕ) := Level n → Level n → ℝ

variable {n : ℕ}

noncomputable def row (x : Grid n) (i : Level n) : ℝ := ∑ j, x i j
noncomputable def slots (x : Grid n) (i : Level n) := 2 * row x i - x i i
noncomputable def jumps (x : Grid n) (j : Level n) : ℝ :=
  ∑ i, if i.val + 1 < j.val then x i j else 0
noncomputable def rootMass (x : Grid n) : ℝ := ∑ i, x i i
noncomputable def height (x : Grid n) : ℝ :=
  x (Fin.last n) (Fin.last n) - ∑ j, jumps x j
noncomputable def volume (x : Grid n) : ℝ := 2 * row x 0
noncomputable def dyad (n : ℕ) : ℝ := 2^n

structure Frame (x : Grid n) : Prop where
  pos : ∀ i j, 0 ≤ x i j
  low : ∀ i j, j < i → x i j = 0
  zero : ∀ i, x i 0 = 0

structure Flow (x : Grid n) : Prop extends Frame x where
  bal : ∀ j, j ≠ 0 → ∑ i, x i j = 2 * row x j

def Integral (x : Grid n) : Prop := ∀ i j, ∃ k : ℕ, x i j = (k:ℝ)

structure Tree (x : Grid n) : Prop extends Flow x where
  whole : Integral x
  trace : rootMass x = 1

variable {x : Grid n}

theorem Frame.row_ge (f : Frame x) (i j : Level n) : x i j ≤ row x i :=
  single_le_sum (f := fun k => x i k) (fun k _ => f.pos i k) (mem_univ j)

theorem Frame.row_pos (f : Frame x) (i : Level n) : 0 ≤ row x i :=
  (f.pos i i).trans (f.row_ge _ _)

theorem Frame.two_slots (f : Frame x) (i j : Level n) (ne : j ≠ i) :
    2 * x i j ≤ slots x i := by
  have h := single_le_sum (f := fun k => x i k) (s := univ.erase i)
    (fun k _ => f.pos i k) (mem_erase.mpr ⟨ne,mem_univ j⟩)
  rw [sum_erase_eq_sub (mem_univ i)] at h
  change x i j ≤ row x i - x i i at h
  unfold slots
  linarith [f.pos i i]

theorem Frame.jumps_pos (f : Frame x) (j : Level n) : 0 ≤ jumps x j := by
  apply sum_nonneg
  intro i _
  split
  · exact f.pos _ _
  · exact le_rfl

theorem Frame.last_row (f : Frame x) :
    row x (Fin.last n) = x (Fin.last n) (Fin.last n) :=
  sum_eq_single (Fin.last n) (fun i _ h => f.low _ _ (lt_of_le_of_ne (Fin.le_last i) h)) (by simp)

theorem Flow.slots_eq (f : Flow x) (j : Level n) (a : j ≠ 0) :
    slots x j = ∑ i, if i < j then x i j else 0 := by
  unfold slots
  rw [← f.bal j a,sub_eq_iff_eq_add]
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq j (fun i => x i j)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne']
  · subst i; simp
  · simp [h.not_gt,h.ne,f.low i j h]

theorem Flow.split (f : Flow x) (i : Fin n) :
    slots x i.succ = x i.castSucc i.succ + jumps x i.succ := by
  rw [f.slots_eq _ (Fin.succ_ne_zero _)]
  unfold jumps
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq i.castSucc (fun j => x j i.succ)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases z : i.castSucc = j
  · subst j; simp
  · rw [ite_eq_right z,zero_add]
    have e : j < i.succ ↔ j.val+1 < i.succ.val := by
      have a : i.castSucc.val ≠ j.val := fun h => z (Fin.ext h)
      rw [Fin.val_castSucc] at a
      rw [Fin.lt_def, Fin.val_succ]
      omega
    simp only [e]

theorem Flow.size_eq (f : Flow x) :
    row x 0 = ∑ i : Fin n, row x i.succ := by
  have c : ∑ j, ∑ i, x i j = 2 * ∑ j : Fin n, row x j.succ := by
    rw [Fin.sum_univ_succ, mul_sum]
    simp only [f.zero,sum_const_zero,zero_add]
    exact sum_congr rfl (fun j _ => f.bal _ (Fin.succ_ne_zero j))
  rw [sum_comm] at c
  change ∑ i, row x i = _ at c
  rw [Fin.sum_univ_succ] at c
  linarith

theorem Flow.size_pos (f : Flow x) (h : x ≠ 0) : 0 < volume x := by
  have p : 0 < ∑ i, row x i := by
    by_contra! h0
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => f.row_pos i)).mp
      (le_antisymm h0 (sum_nonneg (fun i _ => f.row_pos i)))
    apply h
    funext i j
    exact le_antisymm ((f.row_ge _ _).trans_eq (e _ (mem_univ i))) (f.pos _ _)
  rw [Fin.sum_univ_succ,← f.size_eq] at p
  unfold volume
  linarith

theorem Tree.nonzero (t : Tree x) : x ≠ 0 := by
  intro h
  have a := t.trace
  simp [h,rootMass] at a

end LastCut
