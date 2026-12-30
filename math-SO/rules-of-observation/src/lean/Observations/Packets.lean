import Std

/-! Finite lists represent side multisets. Only the side list may be empty
at a positive level. A letter left behind in its packet undoes the letter. -/
namespace Observations

structure Menu (α : Type) where
  alphabetWitness : α
  packets : List (List α)
  positive : ∀ p ∈ packets, 0 < p.length
  cover : ∀ a : α, ∃ p ∈ packets, a ∈ p

variable {α : Type} {M : Menu α}

inductive State (P : Menu α) : List α → List α → Prop where
  | order {u v} : u.Perm v → State P u v
  | packet {p} : p ∈ P.packets → State P p []
  | back {u v} : State P u v → State P v u
  | chain {u v w} : State P u v → State P v w → State P u w
  | extra {u v} (w) : State P u v → State P (u ++ w) (v ++ w)

variable {u v w : List α}

theorem same_word (u : List α) : State M u u := .order (.refl u)

theorem commute (u v : List α) : State M (u ++ v) (v ++ u) :=
  .order List.perm_append_comm

theorem before_word (w : List α) (e : State M u v) : State M (w ++ u) (w ++ v) :=
  (commute _ _).chain ((e.extra w).chain (commute _ _))

theorem together {a b : List α} (e : State M u v) (f : State M a b) :
    State M (u ++ a) (v ++ b) := (e.extra a).chain (before_word v f)

def Home (P : Menu α) (u : List α) := State P u []

theorem home_emission (P : Menu α) : ∃ p, 0 < p.length ∧ Home P p := by
  obtain ⟨p,hp,_⟩ := P.cover P.alphabetWitness
  exact ⟨p,P.positive p hp,.packet hp⟩

theorem undo_letter (P : Menu α) (a : α) : ∃ w, Home P (a :: w) := by
  obtain ⟨p,mem,h⟩ := P.cover a
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  exact ⟨s ++ t,(State.order List.perm_middle.symm).chain (.packet mem)⟩

theorem undo_word (P : Menu α) (u : List α) : ∃ v, Home P (u ++ v) := by
  induction u with
  | nil => exact ⟨[],same_word _⟩
  | cons a u ih =>
    obtain ⟨s,hs⟩ := undo_letter P a
    obtain ⟨t,ht⟩ := ih
    refine ⟨t ++ s, ?_⟩
    have e := before_word [a] ((State.extra s ht) : State P ((u ++ t) ++ s) ([] ++ s))
    rw [List.append_assoc] at e
    exact e.chain hs

theorem drop_common (e : State M (u ++ w) (v ++ w)) : State M u v := by
  obtain ⟨t,ht⟩ := undo_word M w
  have elim (s : List α) : State M (s ++ w ++ t) s := by
    rw [List.append_assoc]
    simpa only [List.append_nil] using before_word s ht
  exact (elim u).back.chain ((e.extra t).chain (elim v))

theorem home_test (h : Home M (u ++ w)) : Home M (v ++ w) ↔ State M u v :=
  ⟨fun hv => drop_common (State.chain h (State.back hv)),
   fun hv => (hv.back.extra w).chain h⟩

theorem complement (P : Menu α) (u v : List α) :
    ∃ w, 0 < w.length ∧ State P (u ++ w) v := by
  obtain ⟨t,ht⟩ := undo_word P u
  obtain ⟨p,hp,home⟩ := home_emission P
  refine ⟨t ++ v ++ p, by simp only [List.length_append]; omega, ?_⟩
  have e := together (State.extra v ht) home
  simpa only [List.append_assoc,List.append_nil,List.nil_append] using e

theorem extend_word (P : Menu α) (u : List α) (n : Nat) :
    ∃ v, n ≤ v.length ∧ State P v u := by
  induction n with
  | zero => exact ⟨u,Nat.zero_le _,same_word u⟩
  | succ n ih =>
    obtain ⟨v,len,h⟩ := ih
    obtain ⟨p,lp,hp⟩ := home_emission P
    exact ⟨p ++ v, by rw [List.length_append]; omega, (State.extra v hp).chain h⟩

structure Obj (α : Type) where
  level : Nat
  side : List α
  nonempty : 0 < level + side.length

def size (x : Obj α) := x.level + x.side.length

def plus (x y : Obj α) : Obj α :=
  ⟨x.level + y.level,x.side ++ y.side, by
    have := x.nonempty
    rw [List.length_append]; omega⟩

def shift (x : Obj α) (d : Nat) (w : List α) : Obj α :=
  ⟨x.level + d, x.side ++ w, by
    have := x.nonempty
    rw [List.length_append]; omega⟩

theorem shift_size (x : Obj α) (d : Nat) (w : List α) :
    size (shift x d w) = size x + (d+w.length) := by
  simp only [size,shift,List.length_append]; omega

theorem plus_size (x y : Obj α) : size (plus x y) = size x + size y := by
  simp only [size,plus,List.length_append]; omega

def markers (n : Nat) (h : 0 < n) : Obj α := ⟨n,[],by simpa using h⟩

def Same (P : Menu α) (m : Nat) (x y : Obj α) :=
  x.level = y.level ∧
  (if m ≤ x.level then State P x.side y.side else x.side.Perm y.side)

variable {x y z : Obj α} {m : Nat}

theorem high_iff (hx : m ≤ x.level) :
    Same M m x y ↔ x.level = y.level ∧ State M x.side y.side := by
  simp only [Same,hx,↓reduceIte]

theorem low_iff (hx : x.level < m) :
    Same M m x y ↔ x.level = y.level ∧ x.side.Perm y.side := by
  simp only [Same,Nat.not_le.mpr hx,↓reduceIte]

theorem same_state (e : Same M m x y) : State M x.side y.side := by
  by_cases h : m ≤ x.level
  · exact ((high_iff h).mp e).2
  · exact .order ((low_iff (by omega : x.level < m)).mp e).2

theorem same_size (e : Same M m x y) (h : x.level < m) : size x = size y := by
  obtain ⟨l,s⟩ := (low_iff h).mp e
  unfold size
  rw [l,s.length_eq]

theorem same_refl (x : Obj α) : Same M m x x := by
  refine ⟨rfl,?_⟩
  split
  · exact same_word _
  · exact .refl _

theorem same_symm (e : Same M m x y) : Same M m y x := by
  refine ⟨e.1.symm,?_⟩
  rw [← e.1]
  split
  · exact (same_state e).back
  · exact ((low_iff (by omega : x.level < m)).mp e).2.symm

theorem same_trans (e : Same M m x y) (f : Same M m y z) : Same M m x z := by
  refine ⟨e.1.trans f.1,?_⟩
  split
  · exact (same_state e).chain (same_state f)
  · have := e.1
    exact ((low_iff (by omega : x.level < m)).mp e).2.trans
      ((low_iff (by omega : y.level < m)).mp f).2

theorem same_shift (e : Same M m x y) (d : Nat) (w : List α) :
    Same M m (shift x d w) (shift y d w) := by
  refine ⟨congrArg (· + d) e.1,?_⟩
  by_cases h : m ≤ (shift x d w).level
  · simp only [h,↓reduceIte]
    exact (same_state e).extra w
  · simp only [h,↓reduceIte]
    change ¬m ≤ x.level + d at h
    exact ((low_iff (by omega : x.level < m)).mp e).2.append (.refl w)

theorem swap_parts (x y : Obj α) : Same M m (plus x y) (plus y x) := by
  refine ⟨Nat.add_comm _ _,?_⟩
  split
  · exact commute _ _
  · exact List.perm_append_comm

end Observations
