import Observations.Surcharge

/-! A split below activation, when neither child can afford the first
distinction. Match exact short side lengths, not just total sizes. -/
namespace Observations.Examples

variable {m t i j : Nat} {a b x y : Obj Bool} {q r : Query Bool}

def Far (n e : Int) := n ≤ e ∨ e ≤ -n

theorem side_long {n : Nat} {u : List Bool} (f : Far n (balance u)) : n ≤ u.length := by
  have := add_bound u
  unfold Far at f
  omega

theorem long_counts {u v d h : Nat} (p : 0 < h)
    (l : 2*h ≤ u+v) (r : 2*h ≤ d) :
    ∃ s z : Nat, s+z=d ∧ (u=s ∨ h ≤ u ∧ h ≤ s) ∧ (v=z ∨ h ≤ v ∧ h ≤ z) := by
  by_cases a : u < h
  · exact ⟨u,d-u,by omega,.inl rfl,.inr (by omega)⟩
  by_cases b : v < h
  · exact ⟨d-v,v,by omega,.inr (by omega),.inl rfl⟩
  exact ⟨h,d-h,by omega,.inr (by omega),.inr (by omega)⟩

theorem length_near (l : i ≤ m+1) (hi : a.level < m)
    (lev : a.level = b.level)
    (w : a.side.length = b.side.length ∨ m+1 ≤ a.side.length ∧ m+1 ≤ b.side.length) :
    Near m i a b := by
  rcases w with e|e
  · refine .inr ⟨hi,by omega,by unfold size; omega,.inr ?_⟩
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff,e]
  exact .inl ⟨.inr (by unfold size; omega),.inr (by unfold size; omega)⟩

theorem inactive_match (l : i ≤ m+1) (d : j ≤ m+1) (hx : x.level < m)
    (eq : x.level = y.level) (u : 2*(m+1) ≤ x.side.length) (v : 2*(m+1) ≤ y.side.length)
    (g : Same first m (plus a b) x) :
    ∃ a' b', plus a' b' = y ∧ Near m i a a' ∧ Near m j b b' := by
  have t := g.1
  obtain ⟨_,p⟩ := (low_iff (by omega : (plus a b).level < m)).mp g
  have z := p.length_eq
  change a.level + b.level = x.level at t
  simp only [plus,List.length_append] at z
  obtain ⟨s,e,h,hs,he⟩ := long_counts (Nat.succ_pos m) (by omega :
    2*(m+1) ≤ a.side.length+b.side.length) v
  have f : (y.side.take s).length = s := by rw [List.length_take]; omega
  have w : (y.side.drop s).length = e := by rw [List.length_drop]; omega
  have := a.nonempty
  have := b.nonempty
  let a' : Obj Bool := ⟨a.level,y.side.take s,by omega⟩
  let b' : Obj Bool := ⟨b.level,y.side.drop s,by omega⟩
  refine ⟨a',b',?_,length_near l (by omega) rfl ?_,length_near d (by omega) rfl ?_⟩
  · simp only [plus,a',b',List.take_append_drop,t,eq]
  · simpa only [a',f] using hs
  · simpa only [b',w] using he

theorem inactive_forward (p : Allowed AnySide i t q) (d : Allowed AnySide j t r)
    (h : ¬Fee m x.level (i+j) (t+1)) (hx : x.level < m) (eq : x.level = y.level)
    (l : 2*(m+1) ≤ x.side.length) (s : 2*(m+1) ≤ y.side.length)
    (u : Yes first m (.parts q r) x) : Yes first m (.parts q r) y := by
  obtain ⟨a,b,f,z,w⟩ := u
  obtain ⟨it,jt⟩ := next_capacity h hx (leaf_positive p) (leaf_positive d)
  obtain ⟨a',b',g,e,v⟩ := inactive_match it jt hx eq l s f
  exact ⟨a',b',g ▸ same_refl _,(early (tighten p) it e).mp z,(early (tighten d) jt v).mp w⟩

end Observations.Examples
