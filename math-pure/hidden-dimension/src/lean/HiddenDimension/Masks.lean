module

public import HiddenDimension.Path

@[expose] public section

namespace LastCut
open Finset
variable {n : ℕ} {a x : Grid n} {r : Level n}

noncomputable def mask (a : Grid n) : Finset (Fin n) :=
  univ.filter fun i => 0 < row a i.succ

theorem mem_mask (a : Grid n) (i : Fin n) : i ∈ mask a ↔ 0 < row a i.succ := by
  simp [mask]

theorem Path.mask_pos (p : Path a r) : (mask a).Nonempty := by
  refine ⟨r.pred p.root_ne,(mem_mask a _).mpr ?_⟩
  rw [Fin.succ_pred]
  exact p.at_root.trans_le (p.row_ge _ _)

theorem Path.reach (p : Path a r) {P : Level n → Prop} (top : P r)
    (edge : ∀ i j, i < j → P j → 0 < a i j → P i) (i : Level n) (h : 0 < row a i) :
    P i := by
  induction v : n-i.val using Nat.strong_induction_on generalizing i with
  | ind b ih =>
    by_cases e : i = r
    · exact e.symm ▸ top
    obtain ⟨j,l,s⟩ := p.more (by rw [p.root,ite_eq_right e]) h
    have le : j.val ≤ n := Fin.le_last j
    have k : n - j.val < b := by rw [Fin.lt_def] at l; omega
    exact edge i j l (ih _ k j (p.child s) rfl) s

theorem Flow.path (f : Flow x) (ne : x ≠ 0) :
    ∃ a r, Path a r ∧ ∀ i j, 0 < a i j → 0 < x i j := by
  obtain ⟨r,v⟩ := f.exists_root ne
  have nz : r ≠ 0 := by intro h;rw [h,f.zero] at v; exact lt_irrefl _ v
  have z (j : Level n) : ∃ i, (j ≠ 0 → i < j) ∧ (j ≠ 0 → 0 < row x j → 0 < x i j) := by
    by_cases h : j = 0
    · exact ⟨0,fun b => (b h).elim,fun b => (b h).elim⟩
    by_cases g : 0 < row x j
    · obtain ⟨i,l,t⟩ := f.outgoing h g
      exact ⟨i,fun _ => l,fun _ _ => t⟩
    exact ⟨0,fun _ => lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h),fun _ y => (g y).elim⟩
  choose next l b using z
  obtain ⟨a,p,e⟩ := build_route r nz next l
  have active (i j : Level n) (h : i < j) (q : 0 < row x j) (w : 0 < a i j) :
      0 < x i j := by
    rw [← e i j h w]
    exact b j (lt_of_le_of_lt (Fin.zero_le _) h).ne' q
  have see (i : Level n) (w : 0 < row a i) : 0 < row x i :=
    p.reach (P := fun i => 0 < row x i) (v.trans_le (f.row_ge _ _))
      (fun u j h q a => (active u j h q a).trans_le (f.row_ge _ _)) i w
  refine ⟨a,r,p,?_⟩
  intro i j w
  rcases lt_trichotomy i j with d|d|d
  · exact active i j d (see j (p.child w)) w
  · subst j
    by_cases h : i = r
    · subst i; exact v
    · simp [p.root,h] at w
  · exact (w.ne' (p.low i j d)).elim

theorem realizable_mask (s : Finset (Fin n)) (ne : s.Nonempty) :
    ∃ a r, Path a r ∧ mask a = s := by
  let u := s.image Fin.succ
  have inside (i : Fin n) : i.succ ∈ u ↔ i ∈ s := by simp [u]
  have nz : 0 ∉ u := by simp [u]
  have nu : u.Nonempty := ne.image _
  let r := u.max' nu
  have hr : r ∈ u := max'_mem _ _
  have root : r ≠ 0 := by intro e;exact nz (e ▸ hr)
  have e (j : Level n) : ∃ i, (j ≠ 0 → i < j) ∧ (i = 0 ∨ i ∈ u) ∧
      ∀ v ∈ u, v < j → v ≤ i := by
    let t := u.filter fun x => x < j
    by_cases h : t.Nonempty
    · have w := mem_filter.mp (max'_mem t h)
      exact ⟨_,fun _ => w.2,Or.inr w.1,fun v p l => le_max' t v (mem_filter.mpr ⟨p,l⟩)⟩
    exact ⟨0,fun n => lt_of_le_of_ne (Fin.zero_le _) n.symm,Or.inl rfl,
      fun v p l => (h ⟨v,mem_filter.mpr ⟨p,l⟩⟩).elim⟩
  choose next l w m using e
  obtain ⟨a,p,g⟩ := build_route r root next l
  have incl (i : Level n) (h : 0 < row a i) : i = 0 ∨ i ∈ u :=
    p.reach (P := fun v => v = 0 ∨ v ∈ u) (Or.inr hr)
      (fun i j lt _ v => by rw [← g i j lt v];exact w j) i h
  have full (i : Level n) (h : i ∈ u) : 0 < row a i := by
    induction eq : n-i.val using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      rcases (show i ≤ r from le_max' u i h).eq_or_lt with z|t
      · rw [z]
        exact p.at_root.trans_le (p.row_ge _ _)
      let v := u.filter fun j => i < j
      have hv : v.Nonempty := ⟨r,mem_filter.mpr ⟨hr,t⟩⟩
      let j := v.min' hv
      have hj : j ∈ v := min'_mem _ _
      obtain ⟨memb,lt⟩ := mem_filter.mp hj
      have jz : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) lt).ne'
      have ev : next j = i := by
        rcases (m j i h lt).eq_or_lt with b|b
        · exact b.symm
        have q := (w j).resolve_left (lt_of_le_of_lt (Fin.zero_le i) b).ne'
        exact ((l j jz).not_ge (min'_le v _ (mem_filter.mpr ⟨q,b⟩))).elim
      have kj : n-j.val < k := by
        have le : j.val ≤ n := Fin.le_last j
        rw [Fin.lt_def] at lt
        omega
      obtain ⟨z,y,d⟩ := p.outgoing jz (ih _ kj j memb rfl)
      have iz := ev.symm.trans (g z j y d)
      rw [iz]
      exact d.trans_le (p.row_ge _ _)
  refine ⟨a,r,p,?_⟩
  ext i
  rw [mem_mask,← inside]
  exact ⟨fun h => (incl _ h).resolve_left (Fin.succ_ne_zero i),full _⟩

end LastCut
