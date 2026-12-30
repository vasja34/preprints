import Observations.Slots

/-! A single function on start names. Repeated occurrences have one
representative, even when the experiment requests other continuations. -/
namespace Observations.Rotor
open Signed

variable {U V : Type} {n : Nat}

def baseIndex (n : Nat) (x : Nat → Term) : Nat → Nat
  | 0 => 0
  | i+1 => forwardRun n (x i) (baseIndex n x i) + 1

def assign (n : Nat) (x : Nat → Term) (i : Nat) := forwardRun n (x i) (baseIndex n x i)

theorem ordered_index (h : 0 < n) (x : Nat → Term) {i j : Nat} (l : i < j) :
    assign n x i < assign n x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have g := long_run h (x (j+1)) (baseIndex n x (j+1))
    change baseIndex n x (j+1) ≤ assign n x (j+1) at g
    rw [baseIndex] at g
    change assign n x j + 1 ≤ assign n x (j+1) at g
    by_cases e : i = j
    · subst i; omega
    have := ih (by omega)
    omega

theorem repeated_starts (W : Wheel U) (h : FullTurn W n) (x : Nat → Term) :
    (∀ i j, run (assign n x i) ≃ₛ run (assign n x j) ↔ i=j) ∧
    (∀ i (s : U), turn W (run (assign n x i)) s = turn W (x i) s) ∧
    ∀ i (s : U) (read : U → V) z,
      showMark W read s (run (assign n x i) ◇ z) = showMark W read s (x i ◇ z) := by
  refine ⟨?_,fun i => transfer W h (x i) _,fun i s read z => same_start W h (x i) _ read s z⟩
  intro i j
  refine ⟨fun e => ?_,fun f => f ▸ Eqv.refl _⟩
  have := run_distinct e
  have a : ¬i < j := fun p => (Nat.ne_of_lt (ordered_index h.1 x p)) this
  have b : ¬j < i := fun p => (Nat.ne_of_lt (ordered_index h.1 x p)) this.symm
  omega

end Observations.Rotor
