module

public import HiddenDimension.Divisibility

@[expose] public section

namespace LastCut
open Finset

variable {n : ℕ} {x a : Grid n}

theorem sum_smaller {ι : Type} [Fintype ι] {b c : ι → ℝ}
    (h : (∑ i, b i) < ∑ i, c i) : ∃ i, b i < c i := by
  by_contra! p
  exact h.not_ge (sum_le_sum (fun i _ => p i))

theorem take_units {ι : Type} [Fintype ι] {w : ι → ℝ} (p : ∀ i, 0 ≤ w i)
    (h : ∀ i, Count (w i)) {z : ℝ} (u : Count z) (l : z ≤ ∑ i, w i) :
    ∃ y : ι → ℝ, (∀ i, Count (y i)) ∧ (∀ i, 0 ≤ y i) ∧
      (∀ i, y i ≤ w i) ∧ ∑ i, y i = z := by
  classical
  obtain ⟨k,rfl⟩ := u
  induction k with
  | zero => exact ⟨fun _ => 0,fun _ => count_zero,fun _ => le_rfl,p,by simp⟩
  | succ k ih =>
    rw [Nat.cast_succ] at l
    obtain ⟨y,v,r,s,e⟩ := ih (by linarith)
    obtain ⟨i,a⟩ := sum_smaller (b := y) (c := w) (by linarith)
    have extra := ((h i).sub (v i) a.le).unit (sub_pos.mpr a)
    refine ⟨fun j => y j + if i = j then 1 else 0,?_,?_,?_,?_⟩
    · intro j
      apply (v j).add
      split
      · exact ⟨1,by simp⟩
      · exact count_zero
    · intro j
      apply add_nonneg (r j)
      split <;> norm_num
    · intro j
      by_cases z : i = j
      · subst j; simp only [ite_true]; linarith
      · simpa [z] using s j
    · rw [sum_add_distrib,e]
      simp

theorem slot_order (le : a ≤ x) (j : Level n) :
    slots a j ≤ slots x j := by
  have h := sum_le_sum (s := univ.erase j) (fun i _ => le j i)
  rw [sum_erase_eq_sub (mem_univ j),sum_erase_eq_sub (mem_univ j)] at h
  unfold slots row
  linarith [le j j]

structure Branch (x a : Grid n) (q : Level n) : Prop extends Frame a where
  whole : Integral a
  le : a ≤ x
  single : rootMass a = 1
  blank : ∀ i j, j ≤ q → i < j → a i j = 0
  done : ∀ j, q < j → ∑ i, a i j = 2 * row a j

theorem Flow.bud (f : Flow x) (u : Integral x) (ne : x ≠ 0) :
    ∃ a, Branch x a (Fin.last n) := by
  obtain ⟨r,d,m⟩ := f.mark ne
  obtain ⟨a,s⟩ := start f m
  refine ⟨a,s.toFrame,s.whole,?_,?_,s.blank,?_⟩
  · intro i j
    change a i j ≤ x i j
    rcases lt_trichotomy i j with h|h|h
    · rw [s.blank _ _ (Fin.le_last _) h]
      exact f.pos _ _
    · subst j
      rw [s.root]
      split
      · rename_i e
        subst i
        exact Count.unit (u _ _) m.available
      · exact f.pos _ _
    · rw [s.low _ _ h]
      exact f.pos _ _
  · simp [rootMass,s.root]
  · exact fun j h => ((Fin.le_last j).not_gt h).elim

theorem Branch.transfer {q : Level n} (b : Branch x a q) (f : Flow x)
    (u : Integral x) (p : Level n) (prev : p.val+1=q.val) :
    ∃ t, Branch x t p := by
  have nz : q ≠ 0 := by intro h; rw [h] at prev; simp at prev
  have w : Count (row a q) := count_sum (b.whole q)
  have count : Count (slots a q) := by
    rw [slots,two_mul]
    exact (w.add w).sub (b.whole _ _) (by linarith [b.row_ge q q,b.row_pos q])
  let cap := fun i => if i < q then x i q else 0
  have c (i : Level n) : Count (cap i) := by
    unfold cap
    split
    · exact u i q
    · exact count_zero
  have z (i : Level n) : 0 ≤ cap i := by obtain ⟨k,e⟩ := c i;rw [e];exact Nat.cast_nonneg _
  have room : slots a q ≤ ∑ i, cap i := by
    rw [show ∑ i, cap i = slots x q from (f.slots_eq q nz).symm]
    exact slot_order b.le q
  obtain ⟨y,v,r,s,e⟩ := take_units z c count room
  let t : Grid n := fun i j => if j = q then a i j + y i else a i j
  have zero (i : Level n) (l : q ≤ i) : y i = 0 :=
    le_antisymm (by simpa [cap,l.not_gt] using s i) (r i)
  have ge (i j : Level n) (l : q ≤ i) : t i j = a i j := by simp [t,zero i l]
  have roweq (j : Level n) (l : q ≤ j) : row t j = row a j :=
    sum_congr rfl fun k _ => ge _ _ l
  have diag (i : Level n) : t i i = a i i := by
    by_cases e : i = q
    · exact ge _ _ e.ge
    · simp [t,e]
  refine ⟨t,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i j
    unfold t
    split
    · exact add_nonneg (b.pos _ _) (r i)
    · exact b.pos _ _
  · intro i j l
    by_cases v : j = q
    · rw [ge _ _ (v ▸ l.le),b.low _ _ l]
    · simp [t,v,b.low _ _ l]
  · intro i
    simp [t,Ne.symm nz,b.zero]
  · intro i j
    unfold t
    split
    · exact Count.add (b.whole _ _) (v _)
    · exact b.whole _ _
  · intro i j
    change t i j ≤ x i j
    by_cases v : j = q
    · subst j
      rcases lt_or_ge i q with l|l
      · simp only [t,ite_true,b.blank i q le_rfl l,zero_add]
        simpa [cap,l] using s i
      · rw [ge _ _ l];exact b.le _ _
    · simp only [t,ite_eq_right v];exact b.le _ _
  · simp only [rootMass,diag];exact b.single
  · intro i j le l
    rw [Fin.le_def] at le
    have v : j < q := Fin.lt_def.mpr (by omega)
    simp [t,v.ne,b.blank _ _ v.le l]
  · intro j lt
    have g : q ≤ j := by rw [Fin.lt_def] at lt; exact Fin.le_def.mpr (by omega)
    rw [roweq _ g]
    rcases g.eq_or_lt with k|k
    · subst j
      have col : ∑ i, a i q = a q q := by
        apply sum_eq_single q
        · intro i _ ne
          rcases lt_or_gt_of_ne ne with low|high
          · exact b.blank _ _ le_rfl low
          · exact b.low _ _ high
        · simp
      simp only [t,ite_true,sum_add_distrib,col,e,slots]
      ring
    · simp only [t,ite_eq_right k.ne']
      exact b.done _ k

theorem component (f : Flow x) (u : Integral x) (ne : x ≠ 0) :
    ∃ a, Tree a ∧ a ≤ x := by
  have all (q : Level n) : ∃ a, Branch x a q := by
    induction q using Fin.reverseInduction with
    | last => exact f.bud u ne
    | cast i ih =>
      obtain ⟨a,b⟩ := ih
      exact b.transfer f u i.castSucc rfl
  obtain ⟨a,b⟩ := all 0
  exact ⟨a,⟨⟨b.toFrame,fun j nz => b.done _ (lt_of_le_of_ne (Fin.zero_le _) nz.symm)⟩,
    b.whole,b.single⟩,b.le⟩

end LastCut
