module

public import History.NestedFlags

@[expose] public section

/-! Both signs of the central comparison on the same subspaces. -/
namespace History
noncomputable section
open Sector LineCode Module Row

def centralTile (k : Sector) : Tile := (k,false,false,false)

def centralBlock (k : Sector) : Row → Code
  | x => tileX false (centralTile k)
  | y => tileY false (centralTile k)
  | z => tileZ false (centralTile k)
  | ref => (box false false,box false false)

def auxiliaryBlock (large : Bool) (k : Sector) (tag : Bool) : Code :=
  match k with
  | pairs => (box false (large || tag),box (large || tag) (large || tag))
  | ordinary => (box (large && !tag) (large && !tag),box (large && !tag) true)
  | tilted => (box large large,box false true)

def markedBlocks (f : Sector → Bool → Code) : FourSpace :=
  fun s => part (f s.1.1 s.2.2.2)

def secondCut (large : Bool) := markedBlocks (auxiliaryBlock large)

theorem ordered_auxiliary : secondCut false ≤ secondCut true := by
  have le (k : Sector) (b : Bool) :
      partMeet (auxiliaryBlock false k b) (auxiliaryBlock true k b) = auxiliaryBlock false k b := by
    cases k <;> cases b <;> decide
  exact fun s => part_le (le s.1.1 s.2.2.2)

theorem central_identity (r : Row) (pos : r ≠ ref) :
    fourMark false false r = markedBlocks fun k _ => centralBlock k r := by
  funext s
  rcases s with ⟨⟨k,a,b,e⟩,u⟩
  cases r <;> cases k <;> first | rfl | contradiction

theorem marked_meet (f g : Sector → Bool → Code) :
    markedBlocks f ⊓ markedBlocks g = markedBlocks fun k b => partMeet (f k b) (g k b) :=
  funext fun _ => part_meet _ _

def combinedXY (k : Sector) : Code :=
  if k = pairs then (box false true,box true true) else (box true true,box false true)

theorem combined_eq : fourMark false false x ⊔ fourMark false false y =
    markedBlocks fun k _ => combinedXY k := by
  rw [central_identity _ (by decide),central_identity _ (by decide)]
  funext s
  change part (centralBlock s.1.1 x) ⊔ part (centralBlock s.1.1 y) = part (combinedXY s.1.1)
  cases s.1.1 <;>
    simp [centralBlock,centralTile,combinedXY,tileX,tileY,part,subPlane,maskPlane,
      linePart,Submodule.prod_sup_prod]

variable (c : Calibrated)

def tagCount (f : Sector → Bool → Code) (k : Sector) : ℝ :=
  (2*(partCount (f k true) : ℝ) + (partCount (f k false) : ℝ))/3

theorem marked_rank (f : Sector → Bool → Code) :
    (fourMeasure c).d (markedBlocks f) =
      (tagCount f pairs + tagCount f ordinary + tagCount f tilted)/12 := by
  change integralSum c.w c.p (fun s =>
    (finrank Scalar (part (f s.1.1 s.2.2.2)) : ℝ)) = _
  simp only [part_rank]
  rw [tag_sum c.w c.p (fun s b => (partCount (f s.1 b) : ℝ)),
    ← sector_masses c.law (tagCount f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold tagCount
  ring

theorem both_sizes (large : Bool) :
    (fourMeasure c).d (secondCut large) = if large then 2/3 else 1/3 := by
  rw [secondCut,marked_rank]
  cases large <;> norm_num [tagCount,partCount,lineCount,auxiliaryBlock,Bool.toNat]

theorem both_intersections (large : Bool) (r : Row) (pos : r ≠ ref) :
    (fourMeasure c).d (secondCut large ⊓ fourMark false false r) =
      if large then 4/9 else 5/18 := by
  rw [secondCut,central_identity r pos,marked_meet,marked_rank]
  cases r <;> cases large <;> first | contradiction |
    norm_num [tagCount,partCount,lineCount,auxiliaryBlock,Bool.toNat,centralBlock,
      centralTile,partMeet,lineMeet,tileX,tileY,tileZ]

def firstComparison : Comparison (fourCuts c false false) (1/3) (1/18) where
  H := secondCut false
  mass := both_sizes c false
  loss r pos := by
    change 1/3 - (fourMeasure c).d (secondCut false ⊓ fourMark false false r) ≤ _
    rw [both_intersections c false r pos]
    norm_num

def secondComparison : Comparison (fourCuts c false false) (2/3) (2/9) where
  H := secondCut true
  mass := both_sizes c true
  loss r pos := by
    change 2/3 - (fourMeasure c).d (secondCut true ⊓ fourMark false false r) ≤ _
    rw [both_intersections c true r pos]
    norm_num

theorem saturated_join :
    let a := fourMark false false
    (fourMeasure c).d (a x ⊔ a y ⊔ a z) = 5/6 := by
  let a := fourMark false false
  let d := fourMeasure c
  have xy : d.d (a x ⊔ a y) = 3/4 := by
    rw [show d = fourMeasure c from rfl,show a = fourMark false false from rfl,
      combined_eq,marked_rank]
    norm_num [tagCount,partCount,lineCount,combinedXY,Bool.toNat]
  have zdim : d.d (a z) = 1/2 := (block_singles c false).2.2
  have inter : d.d ((a x ⊔ a y) ⊓ a z) = 5/12 := by
    rw [show d = fourMeasure c from rfl,show a = fourMark false false from rfl,
      combined_eq,central_identity _ (by decide),marked_meet,marked_rank]
    norm_num [tagCount,partCount,lineCount,combinedXY,Bool.toNat,centralBlock,
      centralTile,partMeet,lineMeet,tileZ]
  change d.d (a x ⊔ a y ⊔ a z) = _
  linarith [d.modular (a x ⊔ a y) (a z)]

end
end History
