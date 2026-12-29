module

public import HiddenDimension.Choose

@[expose] public section

namespace LastCut
open Finset

variable {n : ℕ} {x a : Grid n} {r d q : Level n}

structure Done (x a : Grid n) (d j : Level n) : Prop where
  balance : ∑ i, a i j = 2 * row a j
  sparse : 0 ≤ height x → jumps a j ≤ if j = d then 1 else 0
  used : j = d → 0 < slots a j → 0 < jumps a j

structure Stage (x a : Grid n) (r d q : Level n) : Prop extends Frame a where
  whole : Integral a
  source : ∀ i j, 0 < a i j → 0 < x i j
  root : ∀ i, a i i = if i = r then 1 else 0
  blank : ∀ i j, j ≤ q → i < j → a i j = 0
  done : ∀ j, q < j → Done x a d j

theorem start (f : Flow x) (m : Mark x r d) : ∃ a, Stage x a r d (Fin.last n) := by
  let a : Grid n := fun i j => if i = r ∧ j = r then 1 else 0
  have nz : r ≠ 0 := by
    intro z
    have p := m.available
    rw [z,f.zero] at p
    exact lt_irrefl _ p
  refine ⟨a,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i j
    unfold a
    split <;> norm_num
  · intro i j h
    exact ite_eq_right fun v => h.ne (v.2.trans v.1.symm)
  · intro i
    simp [a,Ne.symm nz]
  · intro i j
    unfold a
    split
    · exact ⟨1,by simp⟩
    · exact count_zero
  · intro i j h
    by_cases p : i = r ∧ j = r
    · rw [p.1,p.2]
      exact m.available
    · simp [a,p] at h
  · intro i
    simp [a]
  · intro i j _ h
    exact ite_eq_right fun v => h.ne (v.1.trans v.2.symm)
  · exact fun j h => ((Fin.le_last j).not_gt h).elim

theorem Stage.active (s : Stage x a r d q) (f : Flow x) (p : 0 < slots a q) :
    0 < row x q := by
  have h : 0 < row a q := by
    unfold slots at p
    linarith [s.pos q q]
  obtain ⟨i,_,ne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact (s.source q i (lt_of_le_of_ne (s.pos _ _) (Ne.symm ne))).trans_le (f.row_ge _ _)

theorem Stage.grow (s : Stage x a r d q) (f : Flow x) (m : Mark x r d)
    (p : Level n) (prev : p.val+1=q.val) : ∃ b, Stage x b r d p := by
  have nz : q ≠ 0 := by intro h; rw [h] at prev; simp at prev
  have w : row a q ≤ slots a q := by
    unfold slots
    linarith [s.row_ge q q]
  have kpos := (s.row_pos q).trans w
  have c : Count (row a q) := count_sum (s.whole q)
  have kwhole : Count (slots a q) := by
    unfold slots
    rw [two_mul]
    exact (c.add c).sub (s.whole q q) (by linarith [s.row_ge q q,s.row_pos q])
  have ktop : q = Fin.last n → slots a q ≤ 1 := by
    intro z
    unfold slots
    rw [z,s.last_row,s.root]
    split <;> norm_num
  obtain ⟨y,h⟩ := f.choose m q nz kwhole kpos (s.active f) ktop
  let b : Grid n := fun i j => if j = q then a i j + y i else a i j
  have ge (i j : Level n) (v : q ≤ i) : b i j = a i j := by simp [b,h.low i v]
  have roweq (j : Level n) (v : q ≤ j) : row b j = row a j :=
    sum_congr rfl fun k _ => ge _ _ v
  have diag (i : Level n) : b i i = a i i := by
    by_cases e : i = q
    · exact ge _ _ e.ge
    · simp [b,e]
  have slotsEq (j : Level n) (v : q ≤ j) : slots b j = slots a j := by
    rw [slots,slots,roweq _ v,diag]
  have jump : jumps b q = nonadj q y := by
    apply sum_congr rfl
    intro i _
    split
    · rename_i e
      have v : i < q := Fin.lt_def.mpr (by omega)
      simp [b,s.blank i q le_rfl v]
    · rfl
  refine ⟨b,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i j
    unfold b
    split
    · exact add_nonneg (s.pos _ _) (h.pos _)
    · exact s.pos _ _
  · intro i j l
    by_cases e : j = q
    · rw [ge _ _ (e ▸ l.le),s.low _ _ l]
    · simp [b,e,s.low _ _ l]
  · intro i
    simp [b,Ne.symm nz,s.zero]
  · intro i j
    unfold b
    split
    · exact Count.add (s.whole _ _) (h.whole _)
    · exact s.whole _ _
  · intro i j v
    by_cases u : 0 < a i j
    · exact s.source _ _ u
    by_cases e : j = q
    · subst j
      simp only [b,ite_true] at v
      exact h.source i (by linarith)
    · simp only [b,ite_eq_right e] at v
      exact (u v).elim
  · intro i
    rw [diag,s.root]
  · intro i j le l
    rw [Fin.le_def] at le
    have v : j < q := Fin.lt_def.mpr (by omega)
    simp [b,v.ne,s.blank _ _ v.le l]
  · intro j lt
    have v : q ≤ j := by rw [Fin.lt_def] at lt; exact Fin.le_def.mpr (by omega)
    rcases v.eq_or_lt with e|l
    · subst j
      refine ⟨?_,?_,?_⟩
      · have col : ∑ i, a i q = a q q := by
          apply sum_eq_single q
          · intro i _ ne
            rcases lt_or_gt_of_ne ne with low|high
            · exact s.blank _ _ le_rfl low
            · exact s.low _ _ high
          · simp
        rw [roweq _ le_rfl]
        simp only [b,ite_true,sum_add_distrib,col,h.total,slots]
        ring
      · rw [jump]
        exact h.clean
      · rw [jump,slotsEq _ le_rfl]
        exact h.hit
    · have done := s.done _ l
      have col (i : Level n) : b i j = a i j := by simp [b,l.ne']
      have eq : jumps b j = jumps a j := by simp only [jumps,col]
      refine ⟨?_,?_,?_⟩
      · rw [roweq _ v]
        simp only [col,done.balance]
      · rw [eq]
        exact done.sparse
      · rw [eq,slotsEq _ v]
        exact done.used


theorem grow_tree (f : Flow x) (m : Mark x r d) : ∃ a, Stage x a r d 0 := by
  suffices h : ∀ q : Level n, ∃ a, Stage x a r d q from h 0
  intro q
  induction q using Fin.reverseInduction with
  | last => exact start f m
  | cast i ih =>
    obtain ⟨a,s⟩ := ih
    exact s.grow f m i.castSucc rfl

theorem Stage.tree (s : Stage x a r d 0) : Tree a := by
  refine ⟨⟨s.toFrame,fun j nz => (s.done j (lt_of_le_of_ne (Fin.zero_le _) nz.symm)).balance⟩,
    s.whole,?_⟩
  simp [rootMass,s.root]

theorem Stage.sign (s : Stage x a r d 0) (f : Flow x) (m : Mark x r d) :
    (0 ≤ height x → 0 ≤ height a) ∧ (height x ≤ 0 → height a ≤ 0) := by
  have t := s.tree
  constructor
  · intro h
    unfold height
    rw [sub_nonneg]
    by_cases e : r = Fin.last n
    · rw [s.root,ite_eq_left e.symm]
      have v : ∑ i, jumps a i ≤ ∑ i : Level n, if i = d then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        rcases (Fin.zero_le i).eq_or_lt with z|q
        · subst i
          rw [no_first_jump]
          split <;> norm_num
        · exact (s.done i q).sparse h
      simpa using v
    · rw [s.root,ite_eq_right (Ne.symm e)]
      have z : ∑ i, jumps x i ≤ 0 := by
        unfold height at h
        have l : x (Fin.last n) (Fin.last n) ≤ 0 :=
          le_of_not_gt fun v => e (m.highest v)
        linarith
      apply sum_nonpos
      intro i _
      by_contra! p
      obtain ⟨j,b,w⟩ := s.has_jump _ p
      have y : 0 < jumps x i := by
        apply sum_pos'
        · intro k _
          split
          · exact f.pos _ _
          · exact le_rfl
        · exact ⟨j,mem_univ _,by rw [ite_eq_left b];exact s.source j i w⟩
      exact (y.trans_le (single_le_sum (fun j _ => f.jumps_pos j)
        (mem_univ i))).not_ge z
  · intro v
    by_contra! w
    have a1 := t.whole.height_ge w
    have b : 0 ≤ ∑ i, jumps a i := sum_nonneg (fun i _ => s.jumps_pos i)
    have rtop : r = Fin.last n := by
      by_contra e
      unfold height at w
      rw [s.root,ite_eq_right (Ne.symm e)] at w
      linarith
    have p := m.demand rtop v
    have d0 : 0 < d := by
      rcases (Fin.zero_le d).eq_or_lt with e|l
      · rw [← e,no_first_jump] at p
        exact (lt_irrefl _ p).elim
      · exact l
    have z : 0 < slots a d := by
      linarith [(t.room d).1,t.remaining d,t.jumps_pos d]
    have pos := (s.done d d0).used rfl z
    have le := single_le_sum (fun i _ => t.jumps_pos i) (mem_univ d)
    unfold height at a1
    rw [s.root,ite_eq_left rtop.symm] at a1
    linarith

theorem supported_tree (f : Flow x) (ne : x ≠ 0) :
    ∃ a, Tree a ∧ (∀ i j, 0 < a i j → 0 < x i j) ∧
      (0 ≤ height x → 0 ≤ height a) ∧ (height x ≤ 0 → height a ≤ 0) := by
  obtain ⟨r,d,m⟩ := f.mark ne
  obtain ⟨a,s⟩ := grow_tree f m
  exact ⟨a,s.tree,s.source,s.sign f m⟩

end LastCut
