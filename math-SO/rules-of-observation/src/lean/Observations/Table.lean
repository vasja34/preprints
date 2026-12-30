import Observations.Designer

/-! Tabulation preserves the returned witness, including the tie rule. -/
namespace Observations

abbrev Table := Array (Array (Option Tree))

def makeTable (c k : Nat) (f : Nat → Nat → Option Tree) : Table :=
  Array.ofFn (fun a : Fin (c+1) => Array.ofFn (fun i : Fin (k+1) => f a i))

def entry (tab : Table) (a i : Nat) : Option Tree :=
  tab[a]?.bind (fun row => (row[i]?).getD none)

def table (m c k : Nat) : Nat → Table
  | 0 => makeTable c k (fun _ _ => none)
  | t+1 =>
    let prev := table m c k t
    makeTable c k (fun a i =>
      if direct m (t+1) a i then some (.leaf a)
      else (pairs a i).findSome? (combine (entry prev) a i))

variable {m c a k i t : Nat}

theorem entry_eq (h : a ≤ c) (b : i ≤ k) (f : Nat → Nat → Option Tree) :
    entry (makeTable c k f) a i = f a i := by
  simp [entry,makeTable,show a < c+1 by omega,show i < k+1 by omega]

theorem same_choice {α β : Type} {f g : α → Option β} {s : List α}
    (h : ∀ u ∈ s, f u = g u) : s.findSome? f = s.findSome? g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.findSome?_cons,List.findSome?_cons,h a (by simp),ih (fun u hu => h u (by simp [hu]))]

theorem tabulation (h : a ≤ c) (b : i ≤ k) :
    entry (table m c k t) a i = search m t a i := by
  induction t generalizing a i with
  | zero => exact entry_eq h b _
  | succ t ih =>
    rw [table,entry_eq h b,search]
    split
    · rfl
    apply same_choice
    rintro ⟨j,d⟩ r
    obtain ⟨l,u⟩ := pairs_iff.mp r
    unfold combine
    dsimp
    rw [ih (by omega : j ≤ c) (by omega : d ≤ k),
      ih (by omega : a-j ≤ c) (by omega : i-d ≤ k)]

variable {α : Type} [DecidableEq α]

def buildQuestion (P : Menu α) (m k t : Nat) (x : Obj α) : Option (Query α) :=
  (entry (table m x.level k t) x.level k).map
    (fun tr => .move 0 (inverseWord P x.side) (compile tr))

theorem build_correct (M : Menu α) (x : Obj α) :
    buildQuestion M m k t x = design M m k t x := by
  rw [buildQuestion,tabulation (Nat.le_refl _) (Nat.le_refl _),design]

end Observations
