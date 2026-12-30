import Observations.Slots

/-! Finite controls. The numerals in these lists stand for answer names.
The same two starts are required throughout a joint trial. -/
namespace Observations.Rotor

def shortLeft : List Nat := [0,0,0,1,2,0,2,1]
def shortRight : List Nat := [0,0,1,0,0,2,1,2]
def longLeft : List Nat := [0,0,0,0,1,0,0,1,1,1,1,0,1,1]
def longRight : List Nat := [0,0,1,0,0,0,0,1,1,0,1,1,1,1]

def atSlot (s : List Nat) (i : Nat) := s[i % s.length]?.getD 0

theorem real_reading (s : List Nat) (x : Fin s.length) (i : Nat) :
    mark s (step (circle s.length) i x) = atSlot s (x.val + i) := by
  unfold mark atSlot
  rw [← position,List.getElem?_eq_getElem (Fin.isLt _)]
  rfl

def starts (s : List Nat) := (List.range s.length).filter (fun i => atSlot s i == 0)

def startPairs (s : List Nat) :=
  let u := starts s
  u.flatMap fun i => ((u.filter (i < ·)).map (fun j => (i,j)))

def matchAt (s : List Nat) (u : Nat × Nat) (k : Nat) :=
  let a := atSlot s (u.1+k)
  let b := atSlot s (u.2+k)
  (a == k-1 && b == k) || (b == k-1 && a == k)

def shortHits (s : List Nat) (ks : List Nat) :=
  (startPairs s).filter fun u => ks.all (matchAt s u)

def longHits (s : List Nat) (ks : List Nat) :=
  (startPairs s).filter fun u => ks.all (fun k => atSlot s (u.1+k) != atSlot s (u.2+k))

def shortRecord (s : List Nat) := [[1],[2]].map (fun ks => (shortHits s ks).length)
def longRecord (s : List Nat) :=
  [[1],[2],[4],[1,2],[1,4],[2,4]].map (fun ks => (longHits s ks).length)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_example :
    shortRecord shortLeft = [2,2] ∧ shortRecord shortRight = [2,2] ∧
    shortHits shortLeft [1,2] = [(1,2)] ∧ shortHits shortRight [1,2] = [] := by
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem long_example :
    longRecord longLeft = [12,12,12,6,6,6] ∧ longRecord longRight = [12,12,12,6,6,6] ∧
    longHits longLeft [1,2,4] = [(0,11),(1,6),(2,3)] ∧ longHits longRight [1,2,4] = [] := by
  decide

theorem triangle (x y z : Bool) : (x != z) = (xor (x != y) (z != y)) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem third_mark :
    let D := showMark (circle 3) (mark [0,1,2]) ⟨2,by decide⟩
    D .a ≠ D .b ∧ D (.a ◇ .a ◇ .a) ≠ D .b ∧ D .a ≠ D (.a ◇ .a ◇ .a) := by
  decide

end Observations.Rotor
