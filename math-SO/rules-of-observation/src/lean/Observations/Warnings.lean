import Observations.Deterministic

/-! Two failed weakenings of the one-rule test. -/
namespace Observations.Tables
variable {α : Type}

def Visible (low : α → Prop) (u : List α) := ∀ x ∈ u, low x

def Track (low : α → Prop) (read : List α → Nat) (u v : List α) :=
  (Visible low u ↔ Visible low v) ∧ (Visible low u → read u = read v)

theorem track_count [DecidableEq α] {S : α → List α → Prop} {s t : List α}
    (low : α → Prop) (x : α)
    (g : ∀ a u, S a u → Track low (List.count x) [a] u) (h : Eqw S s t) :
    Track low (List.count x) s t := by
  induction h with
  | order f =>
    exact ⟨⟨fun p a b => p a (f.mem_iff.mpr b),fun p a b => p a (f.mem_iff.mp b)⟩,
      fun _ => f.count_eq x⟩
  | rule e => exact g _ _ e
  | back _ ih => exact ⟨ih.1.symm,fun p => (ih.2 (ih.1.mpr p)).symm⟩
  | chain _ _ i j =>
    exact ⟨i.1.trans j.1,fun p => (i.2 p).trans (j.2 (i.1.mp p))⟩
  | @extra w a b _ ih =>
    have f (u) : Visible low (u ++ w) ↔ Visible low u ∧ Visible low w := by
      exact ⟨fun t => ⟨fun z p => t z (List.mem_append_left _ p),
        fun z p => t z (List.mem_append_right _ p)⟩,
        fun ⟨i,j⟩ z p => (List.mem_append.mp p).elim (i z) (j z)⟩
    exact ⟨by rw [f,f,ih.1],fun e => by
      rw [List.count_append,List.count_append,ih.2 ((f a).mp e).1]⟩

def tower : Nat → List Nat
  | 0 => [0,0]
  | n+1 => [n+1,n]

def infiniteSheet (n : Nat) (u : List Nat) := u = tower n

theorem absorbed (n : Nat) : Eqw infiniteSheet [n,n+1] [n+1] :=
  (swap [n] [n+1]).chain (Eqw.rule rfl).back

theorem unbounded (a b : Nat) (h : Eqw infiniteSheet (copies [1] a) (copies [1] b)) :
    a = b := by
  have g (i u) (e : infiniteSheet i u) : Track (· ≤ 1) (List.count 1) [i] u := by
    rw [show u = tower i from e]
    cases i with
    | zero => simp [Track,Visible,tower]
    | succ n =>
      cases n with
      | zero => simp [Track,Visible,tower]
      | succ n => simp [Track,Visible,tower]
  have f := track_count _ _ g h
  have z (n : Nat) : Visible (· ≤ 1) (copies [1] n) := by
    rw [copies_piece]
    intro x e
    rw [List.eq_of_mem_replicate e]; decide
  have e := f.2 (z a)
  simpa [copies_piece,List.count_replicate] using e

def shortBook : Book (Fin 3) where
  nodes := [0,1,2]
  nodup := by decide
  all := by decide
  first := 0
  children := fun x => [x,if x = 2 then 1 else 0]
  positive := by simp

theorem one_column :
    (∃ w, columnEq shortBook 1 1 w) ∧ ¬Eqw (Decl shortBook) [1] [1,1] := by
  constructor
  · refine ⟨fun i => -(unitAt 2 i),?_⟩
    unfold columnEq; decide
  intro h
  have g (i u) (e : Decl shortBook i u) :
      Track (· ≠ 2) (List.count 1) [i] u := by
    rw [show u = shortBook.children i from e]
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [Track,Visible,shortBook]
  have p := (track_count _ _ g h).2 (by simp [Visible])
  cases p

end Observations.Tables
