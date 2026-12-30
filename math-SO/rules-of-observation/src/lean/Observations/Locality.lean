import Observations.OneLetter

/-! Locality of a single split. During induction a marker translation may
raise the current level, so prove this on every fixed active level. -/
namespace Observations
variable {α : Type} {m t i j : Nat} {q r : Query α} {P : α → Prop}
variable {x y a b : Obj α} {M : Menu α}

def SameTwo (M : Menu α) (u v : List α) :=
  (Home M u ↔ Home M v) ∧ (UnitRange M u ↔ UnitRange M v)

theorem keep_length {w : List α} (h : SameTwo M x.side y.side)
    (l : w.length ≤ 1) (g : State M w x.side) :
    ∃ v, v.length = w.length ∧ State M v y.side := by
  by_cases e : Home M x.side
  · have f : Home M y.side := h.1.mp e
    exact ⟨w,rfl,(g.chain e).chain (State.back f)⟩
  obtain ⟨v,z,k⟩ := h.2.mp ⟨w,l,g⟩
  have a : w.length ≠ 0 := by
    intro b
    rw [List.eq_nil_of_length_eq_zero b] at g
    exact e g.back
  have b : v.length ≠ 0 := by
    intro b
    rw [List.eq_nil_of_length_eq_zero b] at k
    exact e (h.1.mpr k.back)
  exact ⟨v,by omega,k⟩

theorem fixed_sizes (lo : a.level < m) (e : b.level = a.level)
    (l : b.side.length = a.side.length) : Near m i a b := by
  refine .inr ⟨lo,by omega,by unfold size; omega,.inr ?_⟩
  rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,l]

theorem short_pair (e : SameTwo M x.side y.side)
    (lx : m ≤ x.level) (ly : x.level = y.level)
    (u : Same M m (plus a b) x) (l : ¬Long m i a) (g : ¬Long m j b)
    (bd : i+j ≤ m+3) :
    ∃ s z, Same M m (plus s z) y ∧ Near m i a s ∧ Near m j b z := by
  have lev : a.level+b.level = x.level := u.1
  unfold Long size at l g
  have len : (a.side ++ b.side).length ≤ 1 := by rw [List.length_append]; omega
  obtain ⟨v,vlen,k⟩ := keep_length e len (same_state u)
  rw [List.length_append] at vlen
  have la : (v.take a.side.length).length = a.side.length := by rw [List.length_take]; omega
  have lb : (v.drop a.side.length).length = b.side.length := by rw [List.length_drop]; omega
  let s : Obj α := ⟨a.level,v.take a.side.length,by rw [la]; exact a.nonempty⟩
  let z : Obj α := ⟨b.level,v.drop a.side.length,by rw [lb]; exact b.nonempty⟩
  have p : (plus s z).level = y.level := lev.trans ly
  refine ⟨s,z,(high_iff (by omega : m ≤ (plus s z).level)).mpr ⟨p,?_⟩,
    fixed_sizes (by omega) rfl la,fixed_sizes (by omega) rfl lb⟩
  simpa only [plus,s,z,List.take_append_drop] using k

theorem local_forward (p : Allowed P i t q) (k : Allowed P j t r)
    (bd : i+j ≤ m+3) (lx : m ≤ x.level) (ly : x.level = y.level)
    (e : SameTwo M x.side y.side) (w : Yes M m (.parts q r) x) :
    Yes M m (.parts q r) y := by
  obtain ⟨a,b,u,h,f⟩ := w
  have lev : a.level + b.level = y.level := u.1.trans ly
  have g : m ≤ y.level := by omega
  by_cases c : i ≤ 1
  · obtain ⟨s,_,d⟩ := free_child (m:=m) M y b g (by omega : b.level + a.level = y.level)
    exact ⟨s,b,same_trans (swap_parts _ _) d,(one_leaf p c a s).mp h,f⟩
  by_cases d : j ≤ 1
  · obtain ⟨s,_,z⟩ := free_child M y a g lev
    exact ⟨a,s,z,h,(one_leaf k d b s).mp f⟩
  by_cases l : Long m i a
  · exact change_long p (by omega) g lev l h f
  by_cases j' : Long m j b
  · obtain ⟨s,z,y',r',q'⟩ := change_long k (by omega) g (by omega : b.level+a.level=y.level) j' f h
    exact ⟨z,s,same_trans (swap_parts _ _) y',q',r'⟩
  obtain ⟨s,z,v,left,right⟩ := short_pair e lx ly u l j' bd
  exact ⟨s,z,v,(early p (by omega) left).mp h,(early k (by omega) right).mp f⟩

theorem split_local (p : Allowed P i t q) (k : Allowed P j t r)
    (bd : i+j ≤ m+3) (lx : m ≤ x.level) (ly : x.level = y.level)
    (e : SameTwo M x.side y.side) :
    Yes M m (.parts q r) x ↔ Yes M m (.parts q r) y :=
  ⟨local_forward p k bd lx ly e,
   local_forward p k bd (by omega) ly.symm ⟨e.1.symm,e.2.symm⟩⟩

end Observations
