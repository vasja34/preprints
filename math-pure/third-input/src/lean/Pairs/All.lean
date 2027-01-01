import Pairs
namespace Pairs

def words : List Nat := List.range 8

def grow (xs : List Nat) (g : Nat) : List Nat := xs ++ xs.map (fun x => x ^^^ g)

def space (gs : List Nat) : List Nat := gs.foldl grow [0]

def allowed : List Nat := space [273,284,211,246,365]

def dot (a x : Nat) : Nat :=
  let t := a &&& x
  (t + t/2 + t/4) % 2

def act (m x : Nat) : Nat :=
  dot m x + 2 * dot (m/8) x + 4 * dot (m/64) x

def pairTest (m x y : Nat) : Bool :=
  allowed.any (fun n => act n x == act m x && act n y == act m y)

def planeChanges (l : Nat) : List Nat :=
  space [l, 8*l, 64*l]

def possible (m l : Nat) : Bool :=
  (planeChanges l).any (fun u => allowed.contains (m ^^^ u))

def count (m : Nat) : Nat :=
  ((List.range 7).filter fun l => possible m (l+1)).length

theorem first_match : act 135 3 = act 320 3 ∧ act 135 6 = act 320 6 ∧
    allowed.contains 135 = true := by decide

theorem third_mismatch : act 135 4 ≠ act 320 4 := by decide

theorem outside : allowed.contains 320 = false := by decide

theorem inside : allowed.contains 0 = true := by decide

theorem seven_planes : count 320 = 7 := by decide

theorem fewer_planes : count 1 = 2 := by decide

theorem failed_pair : pairTest 1 1 4 = false := by decide

set_option maxHeartbeats 2000000 in
theorem all_pairs : (words.all fun x => words.all fun y => pairTest 320 x y) = true := by
  decide +kernel

theorem no_triple :
    (allowed.any fun m => act m 1 == act 320 1 && act m 2 == act 320 2 &&
        act m 4 == act 320 4) = false := by decide

theorem different_digits :
    (space [273,367,192,346,65,313,288]).contains 192 = true ∧
    (space [273,206,270,253,357,288,260]).contains 192 = false := by decide

end Pairs
#print axioms Pairs.outside
#print axioms Pairs.seven_planes
#print axioms Pairs.all_pairs
#print axioms Pairs.failed_pair
