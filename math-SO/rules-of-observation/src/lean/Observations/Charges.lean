import Observations.Boundary

/-! Actual width of a formula, as distinct from a possibly loose allowance. -/
namespace Observations
variable {α : Type} {m t n k : Nat} {q : Query α} {P : α → Prop}

def actualWidth : Query α → Nat
  | .top => 1
  | .neg q | .move _ _ q => actualWidth q
  | .both q r => max (actualWidth q) (actualWidth r)
  | .parts q r => actualWidth q + actualWidth r

theorem width_bound (a : Allowed P k t q) : actualWidth q ≤ k := by
  induction a <;> try simp only [actualWidth]
  all_goals omega

theorem threshold_width (hn : 0 < n) (c : n ≤ 2^t) :
    actualWidth (α:=α) (atLeast t n) = n := by
  induction t generalizing n with
  | zero =>
    rw [Nat.pow_zero] at c
    simp only [atLeast,actualWidth]
    omega
  | succ t ih =>
    by_cases l : n ≤ 1
    · simp only [atLeast,l,↓reduceIte,actualWidth]
      omega
    obtain ⟨a,b,r,s⟩ := halves (by omega : 1 < n) c
    simp only [atLeast,l,↓reduceIte,actualWidth,ih a r,ih b s]
    omega

theorem block_width (hn : 0 < n) : actualWidth (α:=α) (block n) = n+1 := by
  have e := slots_big n
  simp only [block,actualWidth]
  unfold slots at e
  rw [threshold_width hn (Nat.le_trans (Nat.le_succ n) e),
    threshold_width (Nat.succ_pos n) e]
  omega

theorem extra_width (d : m+1 ≤ 2^t) :
    actualWidth (α:=α) (oneExtra m t) = m+3 := by
  rw [oneExtra,actualWidth,actualWidth,block_width (by decide),threshold_width (by omega) d]
  omega

namespace Examples

theorem permitted_iff (u : List Bool) : Reach first onlyA (pair u) ↔ balance u ≤ 0 := by
  constructor
  · intro p
    exact Int.le_of_not_gt (fun g => positive_blocked g p)
  intro h
  let n := (-balance u).toNat
  have f : balance (List.replicate n A) = (n:Int) := by
    simp [balance,List.count_replicate,A,B]
  refine ⟨List.replicate n A,?_,balance_iff.mpr ?_⟩
  · intro i e
    exact (List.mem_replicate.mp e).2
  change balance (u ++ List.replicate n A) = balance []
  rw [balance_add,f,show balance [] = 0 from rfl]
  unfold n
  omega

end Examples
end Observations
