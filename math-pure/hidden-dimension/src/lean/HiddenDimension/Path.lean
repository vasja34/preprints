module

public import HiddenDimension.Hilbert

@[expose] public section

namespace LastCut
open Finset

variable {n : ℕ} {a x : Grid n} {r : Level n}

/-- At each level all outgoing slots use a single smaller label.
    Label zero is a vacancy, so it also participates in the uniqueness condition. -/
structure Path (a : Grid n) (r : Level n) : Prop extends Tree a where
  root : ∀ i, a i i = if i = r then 1 else 0
  unique : ∀ i k j, i < j → k < j → 0 < a i j → 0 < a k j → i = k

theorem Frame.more {j : Level n} (f : Frame x) (z : x j j = 0)
    (p : 0 < row x j) : ∃ i, j < i ∧ 0 < x j i := by
  obtain ⟨i,_,s⟩ := exists_ne_zero_of_sum_ne_zero p.ne'
  have h : 0 < x j i := lt_of_le_of_ne (f.pos _ _) (Ne.symm s)
  rcases lt_trichotomy j i with b|b|b
  · exact ⟨i,b,h⟩
  · subst i; exact (s z).elim
  · exact (s (f.low _ _ b)).elim

theorem Flow.outgoing {j : Level n} (f : Flow x) (nz : j ≠ 0) (p : 0 < row x j) :
    ∃ i, i < j ∧ 0 < x i j := by
  have v : 0 < slots x j := by unfold slots; linarith [f.row_ge j j]
  rw [f.slots_eq j nz] at v
  obtain ⟨i,_,s⟩ := exists_ne_zero_of_sum_ne_zero v.ne'
  by_cases b : i < j
  · rw [ite_eq_left b] at s
    exact ⟨i,b,lt_of_le_of_ne (f.pos _ _) (Ne.symm s)⟩
  · exact (s (ite_eq_right b)).elim

theorem Flow.child {i j : Level n} (f : Flow x) (p : 0 < x i j) : 0 < row x j := by
  have nz : j ≠ 0 := by intro e; rw [e,f.zero] at p;exact lt_irrefl _ p
  have v := single_le_sum (f := fun k => x k j) (fun k _ => f.pos k j) (mem_univ i)
  rw [f.bal _ nz] at v
  linarith

theorem Path.at_root (p : Path a r) : 0 < a r r := by simp [p.root]

theorem Path.root_ne (p : Path a r) : r ≠ 0 := by
  intro h
  have v := p.at_root
  rw [h,p.zero] at v
  exact lt_irrefl _ v

def Unskipped (a : Grid n) (j : Level n) :=
  ∀ i k, i < j → j < k → a i k = 0

theorem Path.order (p : Path a r) (j : Level n) (nz : j ≠ 0) (pos : 0 < row a j) :
    j ≤ r ∧ Unskipped a j := by
  induction e : n - j.val using Nat.strong_induction_on generalizing j with
  | ind b ih =>
    have later (k : Level n) (h : j < k) (q : 0 < row a k) :
        k ≤ r ∧ Unskipped a k := by
      have t := Fin.le_last k
      have v : n-k.val < b := by
        have l : k.val ≤ n := t
        rw [Fin.lt_def] at h
        omega
      exact ih _ v k (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)) q rfl
    by_cases z : j = r
    · refine ⟨z.le,?_⟩
      intro i k _ h
      exact le_antisymm (le_of_not_gt fun v =>
        (z ▸ h : r < k).not_ge (later k h (p.child v)).1) (p.pos _ _)
    have zero : a j j = 0 := by rw [p.root,ite_eq_right z]
    obtain ⟨k,h,t⟩ := p.more zero pos
    have g := later k h (p.child t)
    refine ⟨h.le.trans g.1,?_⟩
    intro i l b d
    apply le_antisymm _ (p.pos _ _)
    by_contra! v
    rcases lt_trichotomy k l with u|u|u
    · exact v.ne' (g.2 _ _ (b.trans h) u)
    · subst l
      exact b.ne (p.unique i j k (b.trans h) h v t)
    · exact t.ne' ((later l d (p.child v)).2 _ _ d u)

theorem Path.on_column (p : Path a r) (j : Level n) {i : Level n} (l : i < j)
    (v : 0 < a i j) : a i j = slots a j := by
  have nz := (lt_of_le_of_lt (Fin.zero_le _) l).ne'
  rw [p.slots_eq _ nz,sum_eq_single i]
  · exact (ite_eq_left l).symm
  · intro k _ ne
    split
    · rename_i g
      exact le_antisymm (le_of_not_gt fun t => ne (p.unique k i j g l t v)) (p.pos _ _)
    · rfl
  · simp

theorem build_route (r : Level n) (nz : r ≠ 0) (next : Level n → Level n)
    (lt : ∀ j, j ≠ 0 → next j < j) :
    ∃ a, Path a r ∧ ∀ i j, i < j → 0 < a i j → next j = i := by
  let after (q : Level n) := fun a : Grid n =>
    Frame a ∧ Integral a ∧ (∀ i, a i i = if i = r then 1 else 0) ∧
    (∀ i j, j ≤ q → i < j → a i j = 0) ∧
    (∀ j, q < j → ∑ i, a i j = 2 * row a j) ∧
    ∀ i j, i < j → 0 < a i j → next j = i
  have step (q : Level n) : ∃ a, after q a := by
    induction q using Fin.reverseInduction with
    | last =>
      let a : Grid n := fun i j => if i = r ∧ j = r then 1 else 0
      have v (i j : Level n) (p : 0 < a i j) : i = j := by
        by_cases h : i = r ∧ j = r
        · exact h.1.trans h.2.symm
        · simp [a,h] at p
      have off (i j : Level n) (l : i ≠ j) : a i j = 0 :=
        ite_eq_right fun h => l (h.1.trans h.2.symm)
      refine ⟨a,⟨?_,fun i j l => off i j l.ne',?_⟩,?_,?_,fun i j _ h => off i j h.ne,
        fun j h => ((Fin.le_last j).not_gt h).elim,fun i j h p => (h.ne (v i j p)).elim⟩
      · intro i j
        unfold a
        split <;> norm_num
      · intro i
        simp [a,Ne.symm nz]
      · intro i j
        unfold a
        split
        · exact ⟨1,by simp⟩
        · exact count_zero
      · intro i
        simp [a]
    | cast k ih =>
      obtain ⟨a,f,u,g,z,b,y⟩ := ih
      let j := k.succ
      let i := next j
      have l : i < j := lt _ (Fin.succ_ne_zero k)
      have v : Count (row a j) := count_sum (u j)
      have c : Count (slots a j) := by
        rw [slots,two_mul]
        exact (v.add v).sub (u _ _) (by linarith [f.row_ge j j,f.row_pos j])
      have p : 0 ≤ slots a j := by unfold slots;linarith [f.row_ge j j,f.row_pos j]
      let t : Grid n := fun x w => if x = i ∧ w = j then slots a j else a x w
      have he (x w : Level n) (ne : x ≠ i) : t x w = a x w := by simp [t,ne]
      have ve (x w : Level n) (ne : w ≠ j) : t x w = a x w := by simp [t,ne]
      refine ⟨t,⟨?_,?_,fun x => ve x 0 (Fin.succ_ne_zero k).symm |>.trans (f.zero x)⟩,
        ?_,?_,?_,?_,?_⟩
      · intro x w
        unfold t
        split
        · exact p
        · exact f.pos _ _
      · intro x w h
        unfold t
        split
        · rename_i e
          exact (h.not_ge (by rw [e.1,e.2];exact l.le)).elim
        · exact f.low _ _ h
      · intro x w
        unfold t
        split
        · exact c
        · exact u _ _
      · intro x
        unfold t
        split
        · rename_i e
          exact (l.ne (e.1.symm.trans e.2)).elim
        · exact g _
      · intro x w h lt
        have jh : w < j := lt_of_le_of_lt h Fin.castSucc_lt_succ
        rw [ve _ _ jh.ne]
        exact z _ _ jh.le lt
      · intro w wh
        have ge : j ≤ w := by
          rw [Fin.lt_def,Fin.val_castSucc] at wh
          exact Fin.le_def.mpr wh
        have re : row t w = row a w := sum_congr rfl fun a _ => he _ _ (l.trans_le ge).ne'
        rw [re]
        rcases ge.eq_or_lt with e|d
        · subst w
          have m (x : Level n) : t x j = a x j + pile i (slots a j) x := by
            by_cases h : x = i
            · subst x
              simp [t,pile,show a i j = 0 from z _ _ le_rfl l]
            · simp [t,pile,h,Ne.symm h]
          have eq : ∑ x, a x j = a j j := by
            apply sum_eq_single j
            · intro x _ h
              rcases lt_or_gt_of_ne h with lo|hi
              · exact z _ _ le_rfl lo
              · exact f.low _ _ hi
            · simp
          simp only [m,sum_add_distrib,eq,pile_total,slots]
          ring
        · simp only [show ∀ x, t x w = a x w from fun x => ve x w d.ne']
          exact b w d
      · intro x w h v
        unfold t at v
        split at v
        · rename_i e
          rw [e.1,e.2]
        · exact y x w h v
  obtain ⟨a,f,u,g,_,b,y⟩ := step 0
  refine ⟨a,⟨⟨⟨f,fun j ne => b _ (lt_of_le_of_ne (Fin.zero_le _) ne.symm)⟩,
    u,by simp [rootMass,g]⟩,g,?_⟩,y⟩
  exact fun i k j l h v w => (y i j l v).symm.trans (y k j h w)

end LastCut
