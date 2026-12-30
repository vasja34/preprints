import Observations.Packets

/-! Actual moves at a fixed level, arbitrary representatives, and two ways to
cut a visible spelling. There is no assumption of a group of return states. -/
namespace Observations

variable {α : Type} {M : Menu α} {m : Nat}

inductive Edit (P : Menu α) (m : Nat) : Obj α → Obj α → Prop where
  | order {x y} : x.level = y.level → x.side.Perm y.side → Edit P m x y
  | erase {x y} (p) : p ∈ P.packets → m ≤ x.level → x.level = y.level →
      x.side = p ++ y.side → Edit P m x y
  | back {x y} : Edit P m x y → Edit P m y x
  | chain {x y z} : Edit P m x y → Edit P m y z → Edit P m x z

variable {x y z : Obj α}

theorem edit_sound (h : Edit M m x y) : Same M m x y := by
  induction h with
  | order e p => exact ⟨e,by split; exact .order p; exact p⟩
  | erase p hp hi e w =>
    refine (high_iff hi).mpr ⟨e,?_⟩
    rw [w]
    exact (State.packet hp).extra _
  | back _ ih => exact same_symm ih
  | chain _ _ i j => exact same_trans i j

def atLevel (n : Nat) (hn : 0 < n) (s : List α) : Obj α :=
  ⟨n,s,by omega⟩

theorem lift_moves {u v : List α} (e : State M u v) {n : Nat} (hn : 0 < n)
    (h : m ≤ n) (w : List α) :
    Edit M m (atLevel n hn (u ++ w)) (atLevel n hn (v ++ w)) := by
  induction e generalizing w with
  | order q => exact .order rfl (q.append (.refl _))
  | packet hp => exact .erase _ hp h rfl rfl
  | back _ ih => exact (ih w).back
  | chain _ _ i j => exact (i w).chain (j w)
  | extra t _ ih => simpa only [List.append_assoc] using ih (t ++ w)

theorem actual_paths (hm : 0 < m) : Same M m x y ↔ Edit M m x y := by
  refine ⟨fun e => ?_,edit_sound⟩
  by_cases h : m ≤ x.level
  · obtain ⟨l,q⟩ := (high_iff h).mp e
    have f := lift_moves q (by omega : 0 < x.level) h []
    simp only [List.append_nil] at f
    exact f.chain (Edit.order l (.refl _))
  · obtain ⟨l,q⟩ := (low_iff (by omega : x.level < m)).mp e
    exact .order l q

def Spells (P : Menu α) (m n : Nat) (x : Obj α) :=
  ∃ y, Same P m y x ∧ size y = n

def Long (m n : Nat) (x : Obj α) := m ≤ x.level ∨ n ≤ size x

theorem has_length {n : Nat} : Long m n x ↔ ∃ y, Same M m y x ∧ n ≤ size y := by
  constructor
  · rintro (h|h)
    · obtain ⟨v,len,e⟩ := extend_word M x.side (n+1)
      let y : Obj α := ⟨x.level,v,by omega⟩
      exact ⟨y,(high_iff (x:=y) h).mpr ⟨rfl,e⟩,by unfold size; dsimp [y]; omega⟩
    · exact ⟨x,same_refl _,h⟩
  · rintro ⟨y,e,hn⟩
    by_cases h : m ≤ x.level
    · exact .inl h
    · exact .inr ((same_size (same_symm e) (by omega)).symm ▸ hn)

theorem literal_cut {i j : Nat} (hi : 0 < i) (hj : 0 < j) (e : size x = i+j) :
    ∃ u v, plus u v = x ∧ size u = i ∧ size v = j := by
  let a := min i x.level
  let b := i-a
  have il : i ≤ x.level + x.side.length := by unfold size at e; omega
  have bl : b ≤ x.side.length := by unfold b a; omega
  have eq : a + (x.side.take b).length = i := by
    rw [List.length_take]; unfold b a; omega
  have eq' : (x.level-a) + (x.side.drop b).length = j := by
    rw [List.length_drop]; unfold size at e; unfold b a; omega
  let u : Obj α := ⟨a,x.side.take b,by omega⟩
  let v : Obj α := ⟨x.level-a,x.side.drop b,by omega⟩
  refine ⟨u,v,?_,eq,eq'⟩
  have l : a + (x.level-a) = x.level := by unfold a; omega
  simp only [plus,u,v,l,List.take_append_drop]

theorem transfer_pair {a b u v : Obj α} (e : Same M m a u) (f : Same M m b v) :
    Same M m (plus a b) (plus u v) := by
  exact same_trans (same_shift e b.level b.side) (same_trans (swap_parts u b)
    (same_trans (same_shift f u.level u.side) (swap_parts v u)))

theorem complete_factor (P : Menu α) (x a : Obj α) (hi : m ≤ x.level)
    (le : a.level ≤ x.level) : ∃ b, Same P m (plus a b) x := by
  obtain ⟨w,pos,q⟩ := complement P a.side x.side
  let b : Obj α := ⟨x.level-a.level,w,by omega⟩
  have l : (plus a b).level = x.level := by dsimp [plus,b]; omega
  exact ⟨b,(high_iff (by omega : m ≤ (plus a b).level)).mpr ⟨l,q⟩⟩

theorem free_child (P : Menu α) (x a : Obj α) (hi : m ≤ x.level)
    {n : Nat} (le : a.level + n = x.level) :
    ∃ b, b.level = n ∧ Same P m (plus a b) x := by
  obtain ⟨b,e⟩ := complete_factor P x a hi (by omega)
  have l := e.1
  change a.level + b.level = x.level at l
  exact ⟨b,by omega,e⟩

theorem at_home (hm : 0 < m) (h : m ≤ x.level) : Spells M m x.level x ↔ Home M x.side := by
  constructor
  · rintro ⟨y,e,s⟩
    have l := e.1
    have hw : y.side = [] := List.eq_nil_of_length_eq_zero (by unfold size at s; omega)
    have q := (same_state e).back
    rw [hw] at q
    exact q
  · intro h0
    by_cases p : 0 < x.level
    · exact ⟨markers _ p,same_symm ((high_iff h).mpr ⟨rfl,h0⟩),Nat.add_zero _⟩
    · exact False.elim (by omega)

end Observations
