import Observations.Profile
import Observations.Conflict
import Observations.Table

/-! Two side letters. The first plate allows AB, the second also BB.
Allowing A itself in addition to AB collapses the return action. -/
namespace Observations.Examples

abbrev A := true
abbrev B := false

def first : Menu Bool where
  alphabetWitness := A
  packets := [[A,B]]
  positive := by simp
  cover := by intro a; cases a <;> simp [A,B]

def second : Menu Bool where
  alphabetWitness := A
  packets := [[A,B],[B,B]]
  positive := by simp
  cover := by intro a; cases a <;> exact ⟨[A,B],by simp,by simp [A,B]⟩

def third : Menu Bool where
  alphabetWitness := A
  packets := [[A,B],[A]]
  positive := by simp
  cover := by intro a; cases a <;> exact ⟨[A,B],by simp,by simp [A,B]⟩

def balance (u : List Bool) : Int := (u.count A : Int) - u.count B

variable {u v : List Bool}

theorem balance_add (s w : List Bool) : balance (s ++ w) = balance s + balance w := by
  simp only [balance,List.count_append]
  omega

theorem preserved (h : State first u v) : balance u = balance v := by
  induction h with
  | order e => rw [balance,balance,e.count_eq A,e.count_eq B]
  | packet e =>
    simp [first] at e
    subst e; rfl
  | back _ i => exact i.symm
  | chain _ _ i j => exact i.trans j
  | extra _ _ i => rw [balance_add,balance_add,i]

def filler : Nat → List Bool
  | 0 => []
  | n+1 => [A,B] ++ filler n

theorem filler_home (n : Nat) : State first (filler n) [] := by
  induction n with
  | zero => exact same_word _
  | succ n ih => exact together (State.packet (p:=[A,B]) (by simp [first])) ih

theorem filler_count (a : Bool) (n : Nat) : (filler n).count a = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [filler,List.count_append,ih]; cases a <;> simp [A,B,Nat.add_comm]

theorem erase_filler (s : List Bool) (n : Nat) : State first (s ++ filler n) s := by
  simpa only [List.append_nil] using before_word s (filler_home n)

theorem balance_iff : State first u v ↔ balance u = balance v := by
  refine ⟨preserved,fun e => ?_⟩
  apply (erase_filler u (v.count B)).back.chain
  apply State.chain _ (erase_filler v (u.count B))
  apply State.order
  apply List.perm_iff_count.mpr
  intro a
  rw [List.count_append,List.count_append,filler_count,filler_count]
  unfold balance at e
  cases a <;> unfold A B at * <;> omega

theorem runs (a b : Nat) : State first (List.replicate a A) (List.replicate b A) ↔ a = b := by
  rw [balance_iff]
  simp [balance,List.count_replicate,A,B]
  omega

theorem parity_kept (h : State second u v) : u.length % 2 = v.length % 2 := by
  induction h with
  | order e => rw [e.length_eq]
  | packet e =>
    simp [second] at e
    rcases e with rfl|rfl <;> rfl
  | back _ i => exact i.symm
  | chain _ _ i j => exact i.trans j
  | extra _ _ i => rw [List.length_append,List.length_append]; omega

theorem like_B (a : Bool) : State second [a] [B] := by
  cases a with
  | false => exact same_word _
  | true =>
    exact drop_common (w:=[B]) ((State.packet (p:=[A,B]) (by simp [second])).chain
      (State.packet (p:=[B,B]) (by simp [second])).back)

theorem parity_reduce (u : List Bool) :
    State second u (List.replicate (u.length % 2) B) := by
  induction u with
  | nil => exact same_word _
  | cons a u ih =>
    have e := together (like_B a) ih
    rw [List.length_cons]
    by_cases h : u.length % 2 = 0
    · rw [show (u.length+1) % 2 = 1 by omega]
      rw [h] at e
      exact e
    rw [show (u.length+1) % 2 = 0 by omega]
    rw [show u.length % 2 = 1 by omega] at e
    exact e.chain (.packet (p:=[B,B]) (by simp [second]))

theorem parity_iff : State second u v ↔ u.length % 2 = v.length % 2 := by
  refine ⟨parity_kept,fun e => ?_⟩
  have a := parity_reduce u
  rw [e] at a
  exact a.chain (parity_reduce v).back

theorem trivial_letter (a : Bool) : State third [a] [] := by
  have e : State third [A] [] := .packet (by simp [third])
  cases a with
  | true => exact e
  | false => exact (e.extra [B]).back.chain (.packet (p:=[A,B]) (by simp [third]))

theorem trivial_return (u : List Bool) : State third u [] := by
  induction u with
  | nil => exact same_word _
  | cons a u ih => exact together (trivial_letter a) ih

theorem all_same (u v : List Bool) : State third u v :=
  (trivial_return _).chain (trivial_return _).back

def pair (u : List Bool) := atLevel 2 (by decide) u
def four (u : List Bool) := atLevel 4 (by decide) u

theorem changed : ¬Yes first 2 (compile (onset 2)) (pair [A,A]) ∧
    Yes second 2 (compile (onset 2)) (pair [A,A]) := by
  have f := onset_plan (by decide : 2 ≤ 2)
  rw [compile_read f,compile_read f]
  change ¬Spells first 2 (pair [A,A]).level (pair [A,A]) ∧ Spells second 2 (pair [A,A]).level (pair [A,A])
  rw [
    at_home (x:=pair [A,A]) (m:=2) (by decide) (by decide),
    at_home (x:=pair [A,A]) (m:=2) (by decide) (by decide)]
  exact ⟨fun e => (by decide : balance [A,A] ≠ balance []) (preserved e),
    parity_iff.mpr rfl⟩

theorem disappears :
    Separates first 2 AnySide 4 2 (pair []) (pair [A,A]) ∧
    Agree first first 2 4 (plus (pair []) (pair [])) (plus (pair [A,A]) (pair [])) ∧
    (∀ k t, Separates first 2 AnySide k t (four []) (four [A,A]) ↔ 8 ≤ k ∧ 3 ≤ t) := by
  have u : ¬State first [] [A,A] := fun e =>
    (by decide : balance [] ≠ balance [A,A]) (preserved e)
  refine ⟨?_,(first_profile (by decide : 2 ≤ 2)).mpr (.inl ⟨by decide,by decide⟩),?_⟩
  · exact (threshold_price (by decide : 2 ≤ 2) rfl rfl u).mpr (by decide)
  intro k t
  exact (price (x:=four []) (y:=four [A,A]) (by decide : 0 < 2) (by decide) rfl u).trans (two_markers k t)

def onlyA (a : Bool) := a = A

theorem positive_blocked (h : 0 < balance u) : ¬Reach first onlyA (pair u) := by
  rintro ⟨w,p,g⟩
  have l : w.count B = 0 := List.count_eq_zero.mpr (fun b => (by unfold onlyA; decide : ¬onlyA B) (p B b))
  have d : balance (u ++ w) = balance [] := preserved g
  rw [balance_add,show balance [] = 0 from rfl] at d
  unfold balance at *
  omega

theorem permitted :
    (¬∃ t, Separates first 2 onlyA 4 t (pair [A]) (pair [A,A])) ∧
    (∃ t, Separates first 2 onlyA 4 t (pair [B]) (pair [A,A])) := by
  have a : ¬State first [A] [A,A] :=
    fun e => (by decide : balance [A] ≠ balance [A,A]) (preserved e)
  have b : ¬State first [B] [A,A] :=
    fun e => (by decide : balance [B] ≠ balance [A,A]) (preserved e)
  rw [restricted (by decide : 2 ≤ 2) rfl rfl a,restricted (by decide : 2 ≤ 2) rfl rfl b]
  exact ⟨fun h => h.elim (positive_blocked (by decide)) (positive_blocked (by decide)),
    .inl ⟨[A],by simp [onlyA],balance_iff.mpr rfl⟩⟩

end Observations.Examples
