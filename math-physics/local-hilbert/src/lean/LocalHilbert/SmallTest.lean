module

public import LocalHilbert.Three

/-! Two short lists, checked by reduction. The upper and lower
certificates have different multiplicities. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Three
open Finset


def rowVotes (i a b c d e f g : Fin 8) : List (Pair 3) × List (Pair 3) :=
  let here (j) := (u i, phi j)
  ([a,a,b,c,d].map here, [b,c,d,b,c,d,b,c,d,e,f,g,e,f,g].map here)

def records := [
    rowVotes 1 1 4 2 6 5 3 7,
    rowVotes 2 3 1 4 5 2 7 6,
    rowVotes 3 6 7 3 4 1 5 2,
    rowVotes 4 7 3 1 2 4 6 5,
    rowVotes 5 4 2 5 7 6 1 3,
    rowVotes 6 5 6 7 1 3 2 4,
    rowVotes 7 2 5 6 3 7 4 1]

def tests : List (Pair 3) := records.flatMap Prod.fst
def display : List (Pair 3) := records.flatMap Prod.snd

theorem counts : tests.length = 35 ∧ display.length = 105 := by decide +kernel

theorem directions : ∀ i : Fin 8, i ≠ 0 →
    X (u i) ≠ 0 ∧ Y (u i) ≠ 0 ∧ (X+Y) (u i) ≠ 0 := by decide +kernel

theorem inverse_test :
    X (u 5) = u 1 ∧ Y (u 7) = u 1 ∧ (X+Y) (u 3) = u 1 ∧ u 5 + u 7 ≠ u 3 := by
  decide +kernel

theorem inputs : ∀ i : Fin tests.length, (tests.get i).1 ≠ 0 ∧
    ((tests.get i).2 (u 1) ≠ 0 ∨ (tests.get i).2 (u 2) ≠ 0 ∨ (tests.get i).2 (u 4) ≠ 0) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem primal : ∀ i j : Fin 8, votes display (dyad (u i) (phi j)) ≤ 36 := by
  decide +kernel

theorem fills : votes display X = 70 ∧ votes display Y = 70 ∧ votes display (X+Y) = 70 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem dual : ∀ i j k : Fin 8, 6 * crossings (mat i j k) ≤ votes tests (mat i j k) := by
  decide +kernel

end LocalHilbert.Three
