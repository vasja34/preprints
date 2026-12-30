import Std

/-! Reversible gluing on multisets. The empty list is bookkeeping for
residual contexts. It stays isolated under nonempty declarations. -/
namespace Observations.Tables
variable {α : Type}

inductive Eqw (S : α → List α → Prop) : List α → List α → Prop where
  | order {u v} : u.Perm v → Eqw S u v
  | rule {x y} : S x y → Eqw S [x] y
  | back {u v} : Eqw S u v → Eqw S v u
  | chain {u v w} : Eqw S u v → Eqw S v w → Eqw S u w
  | extra (w) {u v} : Eqw S u v → Eqw S (u ++ w) (v ++ w)

variable {S : α → List α → Prop} {s u v w z : List α} {n a b : Nat}

theorem same (u : List α) : Eqw S u u := .order (.refl _)
theorem swap (u v : List α) : Eqw S (u ++ v) (v ++ u) := .order List.perm_append_comm

theorem in_front (s : List α) (h : Eqw S u v) : Eqw S (s ++ u) (s ++ v) :=
  (swap _ _).chain ((h.extra _).chain (swap _ _))

theorem both (h : Eqw S u v) (g : Eqw S w z) : Eqw S (u ++ w) (v ++ z) :=
  (h.extra _).chain (in_front _ g)

theorem middle (s u v w : List α) : Eqw S (s ++ u ++ (v ++ w)) (s ++ v ++ (u ++ w)) :=
  .order (by
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm))

theorem isolate_empty (h : ∀ x y, S x y → y ≠ []) (e : Eqw S u v) :
    u = [] ↔ v = [] := by
  induction e with
  | order f => rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,f.length_eq]
  | rule p => exact iff_of_false (by simp) (h _ _ p)
  | back _ i => exact i.symm
  | chain _ _ i j => exact i.trans j
  | extra _ _ i => simp only [List.append_eq_nil_iff,i]

def copies (u : List α) : Nat → List α
  | 0 => []
  | n+1 => u ++ copies u n

def SameMaps (S : α → List α → Prop) (a b : Nat) :=
  ∀ u, u ≠ [] → Eqw S (copies u a) (copies u b)

theorem copies_one (u : List α) : copies u 1 = u := by simp [copies]
theorem copies_piece (x : α) (n : Nat) : copies [x] n = List.replicate n x := by
  induction n <;> simp_all [copies,List.replicate_succ]

theorem copies_add (u : List α) (a b : Nat) :
    copies u (a+b) = copies u a ++ copies u b := by
  induction a with
  | zero => simp [copies]
  | succ a ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem copies_sum (S : α → List α → Prop) (u v : List α) (n : Nat) :
    Eqw S (copies (u ++ v) n) (copies u n ++ copies v n) := by
  induction n with
  | zero => exact same _
  | succ n ih =>
    rw [copies,copies,copies]
    exact (in_front _ ih).chain (middle _ _ _ _)

theorem copies_mul (u : List α) (a b : Nat) :
    copies (copies u a) b = copies u (a*b) := by
  induction b with
  | zero => simp [copies]
  | succ b ih => rw [copies,ih,Nat.mul_succ,Nat.add_comm,copies_add]

theorem copies_preserve (h : Eqw S u v) (n : Nat) : Eqw S (copies u n) (copies v n) := by
  induction n with
  | zero => exact same _
  | succ n ih => exact both h ih

theorem copies_length (u : List α) (n : Nat) : (copies u n).length = u.length * n := by
  induction n <;> simp_all [copies,Nat.mul_succ,Nat.add_comm]

theorem positive_copies (l : u ≠ []) (h : 0 < n) : copies u n ≠ [] := by
  rw [Ne,← List.length_eq_zero_iff,copies_length]
  exact Nat.ne_of_gt (Nat.mul_pos (List.length_pos_iff.mpr l) h)

theorem on_letters (p : ∀ x ∈ u, Eqw S (copies [x] a) (copies [x] b)) :
    Eqw S (copies u a) (copies u b) := by
  induction u with
  | nil =>
    have f (n : Nat) : copies ([] : List α) n = [] := by induction n <;> simp_all [copies]
    rw [f,f]; exact same _
  | cons x u ih =>
    exact (copies_sum S [x] u _).chain ((both (p x (by simp))
      (ih (fun y e => p y (by simp [e])))).chain (copies_sum S [x] u _).back)

theorem reduce_to_letters :
    SameMaps S a b ↔ ∀ x, Eqw S (copies [x] a) (copies [x] b) :=
  ⟨fun h x => h [x] (by simp),fun h _ _ => on_letters fun x _ => h x⟩

theorem advance (h : Eqw S (copies u a) (copies u b)) (n : Nat) :
    Eqw S (copies u (a+n)) (copies u (b+n)) := by
  rw [copies_add,copies_add]
  exact h.extra _

def Covered (S : α → List α → Prop) (u v : List α) := ∃ w, Eqw S u (v ++ w)

theorem cover_chain (h : Covered S u v) (g : Covered S v w) : Covered S u w := by
  obtain ⟨r,e⟩ := h
  obtain ⟨s,f⟩ := g
  exact ⟨s ++ r,by rw [← List.append_assoc]; exact e.chain (f.extra _)⟩

theorem cover_both (h : Covered S u v) (g : Covered S w z) :
    Covered S (u ++ w) (v ++ z) := by
  obtain ⟨r,e⟩ := h
  obtain ⟨s,f⟩ := g
  exact ⟨r ++ s,(both e f).chain (middle _ _ _ _)⟩

theorem covers (e : Eqw S u v) : Covered S u v :=
  ⟨[],by rw [List.append_nil]; exact e⟩

theorem extract_piece {a : α} (e : a ∈ u) : Covered S u [a] := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem e
  exact ⟨l ++ r,.order List.perm_middle⟩

end Observations.Tables
