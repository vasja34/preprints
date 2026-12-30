import Observations.Intervals

/-! Minimize rounded space under an upper bound on the number of
ordinary blocks. Save a minimizing list. The same recursion decides
the two regions after subtracting the fixed charges. -/
namespace Observations.Examples

def cheaper (a b : Option (List Nat)) :=
  match a,b with
  | none,x | x,none => x
  | some s, some r => if space s ≤ space r then some s else some r

def pick (m : Nat) : Nat → Nat → Option (List Nat)
  | 0, c => if c = 0 then some [] else none
  | n+1, c =>
    if c = 0 then some [] else
      ((List.range (min c (m-1))).map fun i =>
        (pick m n (c - (i+1))).map (List.cons (i+1))).foldr cheaper none

def Candidate (m c n : Nat) (s : List Nat) :=
  Valid m s ∧ s.sum = c ∧ s.length ≤ n

variable {m n c k t : Nat} {s : List Nat} {u v : Option (List Nat)}
variable {L : List (Option (List Nat))}

theorem cheaper_entry (p : cheaper u v = some s) : u = some s ∨ v = some s := by
  cases u <;> cases v <;> simp [cheaper] at *
  · exact p
  · exact p
  · split at p
    · exact .inl (Option.some.inj p)
    · exact .inr (Option.some.inj p)

theorem cheaper_cost (p : u = some s ∨ v = some s) :
    ∃ r, cheaper u v = some r ∧ space r ≤ space s := by
  rcases p with h|h
  · subst u
    cases v with
    | none => exact ⟨_,rfl,Nat.le_refl _⟩
    | some v =>
      simp only [cheaper]
      split
      · exact ⟨_,rfl,Nat.le_refl _⟩
      · exact ⟨_,rfl,by omega⟩
  · subst v
    cases u with
    | none => exact ⟨_,rfl,Nat.le_refl _⟩
    | some u =>
      simp only [cheaper]
      split
      · exact ⟨_,rfl,by omega⟩
      · exact ⟨_,rfl,Nat.le_refl _⟩

theorem fold_entry (p : L.foldr cheaper none = some s) : some s ∈ L := by
  induction L with
  | nil => simp at p
  | cons a u ih =>
    rw [List.foldr_cons] at p
    rcases cheaper_entry p with e|e
    · exact List.mem_cons.mpr (.inl e.symm)
    exact List.mem_cons.mpr (.inr (ih e))

theorem fold_cost (p : some s ∈ L) :
    ∃ r, L.foldr cheaper none = some r ∧ space r ≤ space s := by
  induction L with
  | nil => simp at p
  | cons a u ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp p with e|e
    · exact cheaper_cost (.inl e.symm)
    obtain ⟨r,g,h⟩ := ih e
    obtain ⟨v,d,f⟩ := cheaper_cost (u:=a) (.inr g)
    exact ⟨v,d,Nat.le_trans f h⟩

theorem pick_sound (p : pick m n c = some s) : Candidate m c n s := by
  induction n generalizing c s with
  | zero =>
    rw [pick] at p
    split at p
    · simp at p; subst s; simp [Candidate,Valid]; omega
    contradiction
  | succ n ih =>
    rw [pick] at p
    split at p
    · simp at p; subst s; simp [Candidate,Valid]; omega
    obtain ⟨a,h,d⟩ := List.mem_map.mp (fold_entry p)
    have b := List.mem_range.mp h
    obtain ⟨r,z,rfl⟩ := Option.map_eq_some_iff.mp d
    obtain ⟨v,g,f⟩ := ih z
    exact ⟨valid_cons.mpr ⟨⟨by omega,by omega⟩,v⟩,by rw [List.sum_cons]; omega,
      by rw [List.length_cons]; omega⟩

theorem pick_optimal (p : Candidate m c n s) :
    ∃ r, pick m n c = some r ∧ space r ≤ space s := by
  induction n generalizing c s with
  | zero =>
    obtain ⟨_,h,e⟩ := p
    have a := List.eq_nil_of_length_eq_zero (by omega : s.length=0)
    subst s
    rw [List.sum_nil] at h; subst c
    exact ⟨_,rfl,Nat.le_refl _⟩
  | succ n ih =>
    rw [pick]
    split
    · exact ⟨[],rfl,Nat.zero_le _⟩
    obtain ⟨v,g,t⟩ := p
    cases s with
    | nil => rw [List.sum_nil] at g; omega
    | cons i s =>
      obtain ⟨⟨l,b⟩,w⟩ := valid_cons.mp v
      rw [List.sum_cons] at g
      rw [List.length_cons] at t
      obtain ⟨u,f,d⟩ := ih (show Candidate m (c-i) n s from ⟨w,by omega,by omega⟩)
      let y := fun a => (pick m n (c - (a+1))).map (List.cons (a+1))
      have r : some (i::u) ∈ (List.range (min c (m-1))).map y := by
        refine List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),?_⟩
        unfold y
        rw [show i-1+1=i by omega,f]
        rfl
      obtain ⟨q,z,e⟩ := fold_cost r
      exact ⟨q,z,by rw [space_cons] at e ⊢; omega⟩

end Observations.Examples
