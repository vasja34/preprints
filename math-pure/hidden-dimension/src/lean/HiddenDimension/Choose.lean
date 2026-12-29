module

public import HiddenDimension.Reach

@[expose] public section

namespace LastCut
open Finset

variable {n : ℕ} {x : Grid n}

structure Mark (x : Grid n) (r d : Level n) : Prop where
  available : 0 < x r r
  highest : 0 < x (Fin.last n) (Fin.last n) → r = Fin.last n
  demand : r = Fin.last n → height x ≤ 0 → 0 < jumps x d
  top : 0 < jumps x (Fin.last n) → height x = 0 → d = Fin.last n
  off : 0 < height x → d = 0
  exists_slot : d ≠ 0 → 0 < jumps x d

theorem Flow.mark (f : Flow x) (ne : x ≠ 0) : ∃ r d, Mark x r d := by
  by_cases a : 0 < x (Fin.last n) (Fin.last n)
  · refine ⟨Fin.last n,?_⟩
    by_cases e : 0 < height x
    · exact ⟨0,a,fun _ => rfl,fun _ b => (e.not_ge b).elim,
        fun _ b => (e.ne' b).elim,fun _ => rfl,fun z => (z rfl).elim⟩
    by_cases b : 0 < jumps x (Fin.last n)
    · exact ⟨Fin.last n,a,fun _ => rfl,fun _ _ => b,fun _ _ => rfl,fun h => (e h).elim,fun _ => b⟩
    have v : ∃ j, 0 < jumps x j := by
      by_contra! q
      have y : ∑ j, jumps x j ≤ 0 := sum_nonpos fun j _ => q j
      unfold height at e
      linarith
    obtain ⟨j,h⟩ := v
    exact ⟨j,a,fun _ => rfl,fun _ _ => h,fun u _ => (b u).elim,fun h => (e h).elim,fun _ => h⟩
  obtain ⟨r,b⟩ := f.exists_root ne
  refine ⟨r,0,b,fun h => (a h).elim,?_,?_,fun _ => rfl,fun z => (z rfl).elim⟩
  · intro u
    subst r
    exact (a b).elim
  · intro h t
    linarith [f.remaining (Fin.last n), show jumps x (Fin.last n) ≤ ∑ j, jumps x j from
      single_le_sum (fun j _ => f.jumps_pos j) (mem_univ _),
      show height x = x (Fin.last n) (Fin.last n) - ∑ j, jumps x j from rfl]

noncomputable def nonadj (j : Level n) (y : Level n → ℝ) :=
  ∑ i, if i.val + 1 < j.val then y i else 0

structure Fill (x : Grid n) (d j : Level n) (k : ℝ) (y : Level n → ℝ) : Prop where
  pos : ∀ i, 0 ≤ y i
  low : ∀ i, j ≤ i → y i = 0
  source : ∀ i, 0 < y i → 0 < x i j
  whole : ∀ i, Count (y i)
  total : ∑ i, y i = k
  clean : 0 ≤ height x → nonadj j y ≤ if j = d then 1 else 0
  hit : j = d → 0 < k → 0 < nonadj j y

noncomputable def pile (i : Level n) (k : ℝ) : Level n → ℝ :=
  fun a => if i = a then k else 0

theorem pile_total (i : Level n) (k : ℝ) : ∑ a, pile i k a = k := by simp [pile]

theorem pile_jumps (i j : Level n) (k : ℝ) :
    nonadj j (pile i k) = if i.val+1 < j.val then k else 0 := by
  unfold nonadj
  rw [sum_eq_single i] <;> simp [pile]

theorem fill_pile {d j i : Level n} {k : ℝ} (u : Count k) (p : 0 ≤ k)
    (ij : i < j) (src : 0 < x i j)
    (c : 0 ≤ height x → i.val+1 < j.val → j = d ∧ k ≤ 1)
    (h : j = d → i.val+1 < j.val) : Fill x d j k (pile i k) := by
  refine ⟨?_,?_,?_,?_,pile_total _ _,?_,?_⟩
  · intro a
    unfold pile
    split
    · exact p
    · exact le_rfl
  · intro a v
    simp [pile,(ij.trans_le v).ne]
  · intro a q
    by_cases e : i = a
    · exact e ▸ src
    · simp [pile,e] at q
  · intro a
    unfold pile
    split
    · exact u
    · exact count_zero
  · intro v
    rw [pile_jumps]
    split
    · rename_i b
      rw [ite_eq_left (c v b).1]
      exact (c v b).2
    · split <;> norm_num
  · intro e v
    rw [pile_jumps,ite_eq_left (h e)]
    exact v

theorem one_redirect {d j i a : Level n} {k : ℝ} (u : Count k) (p : 0 < k)
    (e : j = d) (ij : i.val+1 < j.val) (aj : a.val+1 = j.val)
    (src : 0 < x i j) (adj : 0 < x a j) :
    ∃ y, Fill x d j k y := by
  let y := fun z => pile i 1 z + pile a (k-1) z
  have v := u.unit p
  have g : nonadj j y = 1 := by
    have eq : nonadj j y = nonadj j (pile i 1) + nonadj j (pile a (k-1)) := by
      unfold nonadj
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro z _
      simp only [y]
      split <;> simp
    rw [eq,pile_jumps,pile_jumps,ite_eq_left ij,ite_eq_right (by omega),add_zero]
  refine ⟨y,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    unfold y pile
    split_ifs <;> linarith
  · intro z h
    have hi : i ≠ z := by intro t; subst z; rw [Fin.le_def] at h; omega
    have ha : a ≠ z := by intro t; subst z; rw [Fin.le_def] at h; omega
    simp [y,pile,hi,ha]
  · intro z h
    by_cases ei : i = z
    · exact ei ▸ src
    by_cases ea : a = z
    · exact ea ▸ adj
    simp [y,pile,ei,ea] at h
  · intro z
    have one : Count 1 := ⟨1, by simp⟩
    apply Count.add
    · unfold pile
      split
      · exact one
      · exact count_zero
    · unfold pile
      split
      · exact u.sub one v
      · exact count_zero
  · unfold y
    rw [sum_add_distrib,pile_total,pile_total]
    ring
  · intro _
    rw [g,ite_eq_left e]
  · intro _ _
    rw [g]
    norm_num


theorem Flow.choose {r d : Level n} (f : Flow x) (m : Mark x r d)
    (j : Level n) (nz : j ≠ 0) {k : ℝ} (u : Count k) (p : 0 ≤ k)
    (src : 0 < k → 0 < row x j) (at_top : j = Fin.last n → k ≤ 1) :
    ∃ y, Fill x d j k y := by
  rcases p.eq_or_lt with eq|kp
  · subst k
    refine ⟨fun _ => 0,fun _ => le_rfl,fun _ _ => rfl,
      fun _ a => (lt_irrefl _ a).elim,fun _ => count_zero,by simp,?_,?_⟩
    · intro _
      simp only [nonadj,ite_self,sum_const_zero]
      split <;> norm_num
    · exact fun _ a => (lt_irrefl _ a).elim
  obtain ⟨i,rfl⟩ : ∃ i : Fin n, i.succ = j := ⟨j.pred nz,Fin.succ_pred j nz⟩
  by_cases adj : 0 < x i.castSucc i.succ
  · by_cases marked : i.succ = d
    · have a : 0 < jumps x i.succ := by rw [marked]; exact m.exists_slot (marked ▸ nz)
      obtain ⟨z,v,w⟩ := f.has_jump _ a
      exact one_redirect u kp marked v (by simp : i.castSucc.val+1=i.succ.val) w adj
    have h : ¬i.castSucc.val+1 < i.succ.val := by simp
    exact ⟨_,fill_pile u kp.le Fin.castSucc_lt_succ adj (fun _ b => (h b).elim)
      (fun a => (marked a).elim)⟩
  have jp : 0 < jumps x i.succ := by
    have h := f.split i
    unfold slots at h
    linarith [src kp,f.row_ge i.succ i.succ]
  obtain ⟨z,v,w⟩ := f.has_jump _ jp
  have lt : z < i.succ := Fin.lt_def.mpr (by omega)
  refine ⟨_,fill_pile u kp.le lt w ?_ (fun _ => v)⟩
  intro h _
  have e : i.succ = Fin.last n := by
    by_contra q
    linarith [(f.adjacent i).2 q]
  refine ⟨e.trans (m.top (e ▸ jp) ?_).symm,at_top e⟩
  linarith [(f.adjacent i).1]

end LastCut
