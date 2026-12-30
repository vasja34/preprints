import Observations.Access

/-! A fixed stream of names and a stopping criterion that inspects
only replies. Two hits in each row certify that none of its ends is missing. -/
namespace Observations.Trials
open Signed Handle

def visit : Nat → List Int
  | 0 => [0]
  | n+1 => visit n ++ [((n:Int)+1),-((n:Int)+1)]

theorem visited (i : Int) (n : Nat) : i ∈ visit n ↔ i.natAbs ≤ n := by
  induction n with
  | zero => simp [visit]
  | succ n ih =>
    simp only [visit,List.mem_append,ih,List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem once (n : Nat) : (visit n).Nodup := by
  induction n with
  | zero => simp [visit]
  | succ n ih =>
    rw [visit,List.nodup_append]
    refine ⟨ih,by simp; omega,?_⟩
    intro x hx y hy
    rw [visited] at hx
    simp at hy
    omega

theorem tally {xs : List Int} (nd : xs.Nodup) {a b : Int} (e : a ≠ b) :
    xs.countP (fun u => meets u a || meets u b) =
    (if a ∈ xs then 1 else 0) + (if b ∈ xs then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨out,d⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons,ih d]
    by_cases l : x = a
    · subst x
      simp [Ne.symm e,out,meets_self]
      omega
    by_cases r : x = b
    · subst x
      simp [e,out,meets_self]
    simp [meets,l,r,Ne.symm l,Ne.symm r]

theorem two_hits {xs : List Int} (nd : xs.Nodup) {a b : Int} (e : a ≠ b) :
    xs.countP (fun u => meets u a || meets u b) = 2 ↔ a ∈ xs ∧ b ∈ xs := by
  rw [tally nd e]
  by_cases i : a ∈ xs <;> by_cases j : b ∈ xs <;> simp [i,j]

def twice (log : List Reply) := log.countP (·.1) = 2 ∧
    log.countP (·.2.1) = 2 ∧ log.countP (·.2.2) = 2

def scanNames (s : Device) (n : Nat) := (visit n).map (fun i => written s (nameOf i))

variable {s : Device}

theorem scan_table (h : Legal s) (n : Nat) :
    scanNames s n = (visit n).map (hits s) := by
  simp only [scanNames,table h,nameOf,weight_onto]

theorem both_ends (h : Legal s) (n : Nat) :
    twice (scanNames s n) ↔ ∀ i, loc s i ∈ visit n := by
  have d := (sign_rules s).mp h
  have l : loc s lp ≠ loc s lm := by simp only [loc]; omega
  have m : loc s mp ≠ loc s mm := by simp only [loc]; omega
  have r : loc s rp ≠ loc s rm := by simp only [loc]; omega
  rw [scan_table h n]
  simp only [twice,List.countP_map,Function.comp_def,hits,two_hits (once n) l,
    two_hits (once n) m,two_hits (once n) r]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d'⟩,e,f⟩ i
    cases i <;> assumption
  exact fun g => ⟨⟨g _,g _⟩,⟨g _,g _⟩,g _,g _⟩

end Observations.Trials
