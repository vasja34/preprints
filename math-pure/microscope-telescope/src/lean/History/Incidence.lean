module

public import History.Sectors

@[expose] public section

/-! Exact incidences in each block. The fields of a box are the two
coordinates on the same side of the diagonal reference. -/
namespace History
noncomputable section
open Sector LineCode

def tileX (u : Bool) (s : Tile) : Code :=
  let i := !u || s.2.1
  let j := !u || s.2.2.1
  if s.1 = pairs then (box false i,box i false) else (box j false,box false i)

def tileY (u : Bool) (s : Tile) : Code :=
  let j := !u || s.2.2.1
  (box false j,box false j)

def tileZ (u : Bool) (s : Tile) : Code :=
  let i := !u || s.2.1
  let j := !u || s.2.2.1
  let k := !u || s.2.2.2
  match s.1 with
  | pairs => (box false false,box j i)
  | ordinary => (box false false,box j k)
  | tilted => (if j then oblique else box false false,box false k)

def flipBox : LineCode → LineCode
  | box a b => box (!a) (!b)
  | oblique => box false false

def otherX (u : Bool) (s : Tile) : Code :=
  (flipBox (tileX u s).1,flipBox (tileX u s).2)

def oneSide (left keep : Bool) : Code :=
  (box (left && keep) (left && keep), box (!left && keep) (!left && keep))

def twinCount (s : Code) := lineCount (lineMeet s.1 s.2)

theorem tile_nested (s : Tile) :
    partMeet (tileX true s) (tileX false s) = tileX true s ∧
    partMeet (tileY true s) (tileY false s) = tileY true s ∧
    partMeet (tileZ true s) (tileZ false s) = tileZ true s := by
  rcases s with ⟨k,a,b,c⟩
  cases k <;> cases a <;> cases b <;> cases c <;> decide

theorem twin_restrictions (s : Tile) (u : Bool) :
    twinCount (tileX u s) = 0 ∧ twinCount (tileZ u s) = 0 ∧
    2 * twinCount (tileY u s) = partCount (tileY u s) := by
  rcases s with ⟨k,a,b,c⟩
  cases k <;> cases a <;> cases b <;> cases c <;> cases u <;> decide

theorem side_restrictions (i k : Bool) :
    twinCount (oneSide i k) = 0 ∧ partMeet (oneSide i k) (oneSide i true) = oneSide i k := by
  cases i <;> cases k <;> decide

theorem one_side_meet (a : Code) (i k : Bool) :
    partCount (partMeet a (oneSide i k)) =
      if k then (if i then lineCount a.1 else lineCount a.2) else 0 := by
  rcases a with ⟨x,y⟩
  have cut (d : LineCode) (b : Bool) :
      lineCount (lineMeet d (box b b)) = if b then lineCount d else 0 := by
    cases d with
    | oblique => cases b <;> decide
    | box u v => cases u <;> cases v <;> cases b <;> decide
  cases i <;> cases k <;> simp [oneSide,partMeet,partCount,cut]

theorem tile_single (s : Tile) (u : Bool) :
    partCount (tileX u s) = tallyBox (present u) allLevels allLevels s ∧
    partCount (tileY u s) = tallyBox allLevels (present u) allLevels s ∧
    partCount (tileZ u s) = tallyBox allLevels allLevels (present u) s := by
  rcases s with ⟨k,a,b,c⟩
  cases k <;> cases a <;> cases b <;> cases c <;> cases u <;> decide

set_option maxHeartbeats 600000 in
theorem tile_pairs (s : Tile) (u v : Bool) :
    partCount (partMeet (tileX u s) (tileY v s)) = tallyBox (present u) (present v) allLevels s ∧
    partCount (partMeet (tileX u s) (tileZ v s)) = tallyBox (present u) allLevels (present v) s ∧
    partCount (partMeet (tileY u s) (tileZ v s)) = tallyBox allLevels (present u) (present v) s := by
  rcases s with ⟨k,a,b,c⟩
  cases k <;> cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> decide

theorem tile_triple (s : Tile) (u : Bool) :
    partCount (partMeet (tileX u s) (partMeet (tileY u s) (tileZ u s))) =
      tallyBox (present u) (present u) (present u) s := by
  rcases s with ⟨k,a,b,c⟩
  cases k <;> cases a <;> cases b <;> cases c <;> cases u <;> decide

theorem tile_opposite (s : Tile) (u : Bool) :
    partCount (partMeet (tileX u s) (otherX u s)) = 0 ∧
    partCount (partMeet (otherX u s) (tileY u s)) +
      partCount (partMeet (tileX u s) (tileY u s)) = partCount (tileY u s) := by
  rcases s with ⟨k,a,b,c⟩
  cases k <;> cases a <;> cases b <;> cases c <;> cases u <;> decide

end
end History
