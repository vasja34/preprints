import Observations.Turns
import Observations.Decision

/-! All rows in the display experiment and the first Boolean example. -/
namespace Observations.Rotor

def rowsAt (s ks : List Nat) :=
  (starts s).map (fun i => ks.map (fun j => atSlot s (i+j)))

def twoMargins (s : List Nat) (a b : Nat) :=
  let rs := rowsAt s [a,b]
  [[0,0],[0,1],[1,0],[1,1]].map (fun u => rs.count u)

def threePairs (s : List Nat) :=
  [twoMargins s 1 2,twoMargins s 1 4,twoMargins s 2 4]

theorem short_rows :
    starts shortLeft = [0,1,2,5] ∧ starts shortRight = [0,1,3,4] ∧
    rowsAt shortLeft [1,2] = [[0,0],[0,1],[1,2],[2,1]] ∧
    rowsAt shortRight [1,2] = [[0,1],[1,0],[0,2],[2,1]] := by decide

theorem long_rows :
    rowsAt longLeft [1,2,4] = [[0,0,1],[0,0,0],[0,1,0],[1,0,1],[0,1,1],[1,1,1],[1,1,0]] ∧
    rowsAt longRight [1,2,4] = [[0,1,0],[1,0,0],[0,0,1],[0,0,1],[0,1,0],[1,1,1],[1,1,1]] := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem matching_margins :
    threePairs longLeft = [[2,2,1,2],[2,2,1,2],[1,2,2,2]] ∧
    threePairs longRight = threePairs longLeft := by decide

end Observations.Rotor

namespace Observations.Ground
open Signed Signed.Term

def premiseRows :=
  let p := compareMarks a b
  let q := compareMarks (a ◇ b) (b ◇ b)
  ((fillings (boxes p q)).filter (fun u => valueOf (extend u) p)).map
    (fun u => valueOf (extend u) q)

theorem row_counts :
    premiseRows.length = 8 ∧ premiseRows.count true = 4 ∧ premiseRows.count false = 4 := by
  decide

end Observations.Ground
