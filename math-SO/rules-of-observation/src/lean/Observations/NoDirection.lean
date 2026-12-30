import Observations.LongSides

/-! Necessity of the second price. A rejected alternative forces BOTH
children of a successful split to distinguish some pair at their own
level. The remaining argument uses only one exceptional leaf. -/
namespace Observations.Examples

variable {m i j t k : Nat} {n l : Int} {x y : Obj Bool} {q r : Query Bool}

def Flat (m k t : Nat) (q : Query Bool) (n : Int) :=
  ∀ ⦃x y : Obj Bool⦄, ¬ Fee m x.level k t → x.level = y.level →
    Far n (balance x.side) → Far n (balance y.side) →
    (Yes first m q x ↔ Yes first m q y)

theorem flat_raise (p : Flat m k t q n) (h : n ≤ l) : Flat m k t q l := by
  intro x y b e f g
  unfold Far at *
  exact p b e (by unfold Far; omega) (by unfold Far; omega)

theorem translated_far {a b w : Int} (p : Far (n+w) a) (h : -w ≤ b) (g : b ≤ w) :
    Far n (a+b) := by unfold Far at *; omega

theorem flat_move (p : Flat m k t q n) (d : Nat) (w : List Bool) :
    Flat m k t (.move d w q) (n+w.length) := by
  intro x y b e f g
  refine p (x:=shift x d w) (y:=shift y d w)
    (fun h => b (fee_weaken h (Nat.le_add_right _ _) (Nat.le_refl _) (Nat.le_refl _)))
    (congrArg (· + d) e) ?_ ?_
  · simpa only [shift,balance_add] using translated_far f (add_bound w).1 (add_bound w).2
  · simpa only [shift,balance_add] using translated_far g (add_bound w).1 (add_bound w).2

theorem far_sum {a b z : Int} (hn : 0 < n) (f : Far (2*n) (a+b)) (g : Far (2*n) z) :
    ∃ s w, s+w=z ∧ (a=s ∨ Far n a ∧ Far n s) ∧ (b=w ∨ Far n b ∧ Far n w) := by
  by_cases ha : Far n a
  · by_cases hb : Far n b
    · rcases g with h|h
      · exact ⟨-n,z+n,by omega,.inr ⟨ha,.inr (by omega)⟩,.inr ⟨hb,.inl (by omega)⟩⟩
      exact ⟨n,z-n,by omega,.inr ⟨ha,.inl (by omega)⟩,.inr ⟨hb,.inr (by omega)⟩⟩
    unfold Far at *
    exact ⟨z-b,b,by omega,.inr (by omega),.inl rfl⟩
  unfold Far at *
  exact ⟨a,z-a,by omega,.inl rfl,.inr (by omega)⟩

theorem change_far (p : Flat m k t q n) (e : ¬Fee m x.level k t)
    (f : balance x.side = l ∨ Far n (balance x.side) ∧ Far n l) (z : Yes first m q x) :
    ∃ a : Obj Bool, a.level = x.level ∧ balance a.side = l ∧ Yes first m q a := by
  rcases f with d|⟨d,h⟩
  · exact ⟨x,rfl,d,z⟩
  have g : 0 < x.level + (displayWord l 1).length := by
    simp only [displayWord,List.length_append,List.length_replicate]
    omega
  let a : Obj Bool := ⟨x.level,displayWord l 1,g⟩
  have v : balance a.side = l := (word_exact l (by decide : (0:Int) ≤ 1)).1
  exact ⟨a,rfl,v,(p (y:=a) e rfl d (v.symm ▸ h)).mp z⟩

theorem active_forward (p : Allowed AnySide i t q) (s : Allowed AnySide j t r)
    (f : Flat m i t q n) (g : Flat m j t r n) (hn : 0 < n)
    (e : ¬Fee m x.level (i+j) (t+1)) (eq : x.level = y.level) (hx : m ≤ x.level)
    (b : Far (2*n) (balance x.side)) (l' : Far (2*n) (balance y.side))
    (h : Yes first m (.parts q r) x) : Yes first m (.parts q r) y := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,v,d,a,z⟩ := h
  have lev := d.1
  change u.level + v.level = x.level at lev
  obtain ⟨u',eu,hu⟩ := free_child (m:=m) first y v (by omega)
    (by omega : v.level+u.level = y.level)
  obtain ⟨v',ev,hv⟩ := free_child (m:=m) first y u (by omega)
    (by omega : u.level+v.level = y.level)
  have w := extract p eu.symm a (fun t => bad ⟨u',v,same_trans (swap_parts _ _) hu,t,z⟩)
  have h' := extract s ev.symm z (fun t => bad ⟨u,v',hv,a,t⟩)
  have noL : ¬Fee m u.level i t := by
    intro g1
    exact e (lev ▸ fee_join g1 h')
  have noR : ¬Fee m v.level j t := by
    intro g1
    have j' := fee_join g1 w
    rw [Nat.add_comm v.level,Nat.add_comm j i,lev] at j'
    exact e j'
  rw [← preserved (same_state d)] at b
  simp only [plus,balance_add] at b
  obtain ⟨aa,bb,c,left,right⟩ := far_sum hn b l'
  obtain ⟨u₁,ul,ub,uq⟩ := change_far f noL left a
  obtain ⟨v₁,vl,vb,vr⟩ := change_far g noR right z
  have t' : (plus u₁ v₁).level = y.level := by simp only [plus,ul,vl,lev,eq]
  exact bad ⟨u₁,v₁,(high_iff (by omega : m ≤ (plus u₁ v₁).level)).mpr
    ⟨t',balance_iff.mpr (by simp only [plus,balance_add,ub,vb,c])⟩,uq,vr⟩

theorem flat_parts (p : Allowed AnySide i t q) (s : Allowed AnySide j t r)
    (f : Flat m i t q n) (g : Flat m j t r n) (hn : (m : Int)+1 ≤ n) :
    Flat m (i+j) (t+1) (.parts q r) (2*n) := by
  intro x y h l a b
  have hy : ¬Fee m y.level (i+j) (t+1) := l ▸ h
  by_cases active : m ≤ x.level
  · exact ⟨active_forward p s f g (by omega) h l active a b,
      active_forward p s f g (by omega) hy l.symm (by omega) b a⟩
  have dx : 2*(m+1) ≤ x.side.length := side_long (by unfold Far at *; omega)
  have dy : 2*(m+1) ≤ y.side.length := side_long (by unfold Far at *; omega)
  exact ⟨inactive_forward p s h (by omega) l dx dy,
    inactive_forward p s hy (by omega) l.symm dy dx⟩

theorem flat_below (p : Allowed AnySide k t q) (m : Nat) :
    ∃ n : Int, 0 < n ∧ Flat m k t q n := by
  induction p with
  | top => exact ⟨1,by decide,fun _ _ _ _ _ _ => Iff.rfl⟩
  | neg _ i =>
    obtain ⟨d,a,b⟩ := i
    exact ⟨d,a,fun _ _ h e u v => not_congr (b h e u v)⟩
  | both _ _ i j =>
    obtain ⟨a,l,b⟩ := i
    obtain ⟨c,r,d⟩ := j
    have f := flat_raise b (by omega : a ≤ max a c)
    have g := flat_raise d (by omega : c ≤ max a c)
    exact ⟨max a c,by omega,fun _ _ h e u v => and_congr (f h e u v) (g h e u v)⟩
  | move d w _ _ i =>
    obtain ⟨a,l,b⟩ := i
    exact ⟨a+w.length,by omega,flat_move b d w⟩
  | parts p s i j =>
    obtain ⟨a,l,b⟩ := i
    obtain ⟨c,r,d⟩ := j
    let n := max (max a c) ((m : Int)+1)
    have hn : (m : Int)+1 ≤ n := by unfold n; omega
    exact ⟨2*n,by omega,flat_parts p s (flat_raise b (by unfold n; omega))
      (flat_raise d (by unfold n; omega)) hn⟩
  | raise _ h e i =>
    obtain ⟨a,l,b⟩ := i
    exact ⟨a,l,fun _ _ z => b (fun g => z (fee_weaken g (Nat.le_refl _) h e))⟩

end Observations.Examples
