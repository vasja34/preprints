module

public import UnaryHeights.Finite.Exercises
public import UnaryHeights.Finite.Scalar

@[expose] public section

/-! Two orders of calculation and a negative displacement.
The finite calculations have their own carriers. The final scalar statements
are about the local word semantics in every arithmetic Gaussian geometry. -/

namespace HeightTest.Exercise

theorem primitive_line (x y : ℚ) :
    (∃ z : ℚ, x = z / 2 ∧ y = z) ↔ y = 2 * x := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    ring
  · rintro rfl
    exact ⟨2*x,by ring,rfl⟩

/-- The rational columns (1,0) and (1,p) span before taking residues. -/
theorem before_reduction (p : Nat.Primes) (x y : ℚ) :
    (∃ a b : ℚ, a + b = x ∧ (p.val : ℚ) * b = y) ∧
    ((1,0) : ZMod p.val × ZMod p.val) = (1,(p.val : ZMod p.val)) := by
  have d : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  exact ⟨⟨x-y/p.val,y/p.val, by ring, by field_simp⟩, by simp⟩

/-- A finite subgroup is recorded by least nonnegative representatives. -/
abbrev Rows := Finset (ℕ × ℕ)

def slope : Rows := (Finset.range 4).image fun x => (x, (2*x) % 4)

def levelFour (s : Rows) : Rows := s.image fun z => (4*z.1,4*z.2)

def divideRow (s : Rows) : Rows :=
  (s.filter fun z => z.1 % 2 = 0 ∧ z.2 % 2 = 0).image fun z => (z.1/2,z.2/2)

def parity (s : Rows) : Rows := s.image fun z => (z.1 % 2,z.2 % 2)

def rowCounts (s : Rows) : ℕ × ℕ :=
  ((s.image Prod.snd).card, ((s.filter fun z => z.2 = 0).image Prod.fst).card)

def reducedRows (s : Rows) : List (ℕ × ℕ) :=
  (List.range 4).map fun i => rowCounts (parity ((divideRow^[i]) (levelFour s)))

def inactive : Rows := {(0,0)}

theorem cyclic_flags :
    slope.card = 4 ∧ inactive.card = 1 ∧
    rowCounts slope = (2,2) ∧ rowCounts inactive = (1,1) ∧
    reducedRows slope = [(1,1),(1,1),(1,2),(1,2)] ∧
    reducedRows inactive = [(1,1),(1,1),(1,1),(1,1)] := by
  decide +kernel

/-- Two active and two inactive factors. The coordinates are read right to left. -/
def rowMass (n m : ℕ) : ℚ := length (n*n*m*m)

def rowPair (s t : ℕ × ℕ) : ℚ × ℚ := (rowMass s.1 t.1,rowMass s.2 t.2)

def offsets (u : ℚ × ℚ) : ℚ × ℚ := (u.1 - 2, u.2 - 2)

def directRows := List.zipWith rowPair (reducedRows slope) (reducedRows inactive)

def layerFirst : ℚ × ℚ := offsets ((directRows.map Prod.fst).sum,(directRows.map Prod.snd).sum)

def coordinateFirst : ℚ × ℚ := offsets (rowPair (rowCounts slope) (rowCounts inactive))

theorem different_parts :
    directRows = [(0,0),(0,0),(0,1/2),(0,1/2)] ∧ layerFirst = (-2,-1) ∧
    coordinateFirst = (-3/2,-3/2) ∧ layerFirst ≠ coordinateFirst ∧
    layerFirst.1 + layerFirst.2 = -3 ∧ coordinateFirst.1 + coordinateFirst.2 = -3 ∧
    rowMass slope.card inactive.card - 4 = -3 := by
  obtain ⟨a,b,c,d,e,f⟩ := cyclic_flags
  simp only [layerFirst, directRows,coordinateFirst, a,b,c,d,e,f]
  decide +kernel


/-- Binary planes in four channels. Last reads z first, else x first.
The remaining four occurrences are the root zero fibre and two full images. -/
def planeKeys (last : Bool) (v : Finset Point) : List ℚ :=
  let (_,z,x0,x,z0,_,_) := row v
  [height (if last then z else x) 1, height (if last then x0 else z0) 1,
    height 1 1, height 1 1, height 16 1, height 16 1]

def sumKeys (v : Finset Point) : List ℚ :=
  let (_,_,_,_,_,j,k) := row v
  [height j 1,height k 1]

def failure (ks : List ℚ) (a b : List ℚ) : Option (ℕ × ℚ) :=
  (((a.zip b).zipIdx 1).flatMap fun ((h,g),i) =>
     ks.filterMap fun q => if bit h q && !(bit g q) then some (i,q) else none).head?

def gridRead (k : ℕ) := (List.range (2*k+1)).map fun i => ((i : ℚ)-k)/k
def firstRead (k : ℕ) := (List.range (k+1)).map fun i => (i : ℚ)/k

def twoLayers (L : List ℚ) := L.flatMap fun x => [0,1+x]

def questions (a b : List ℚ) : List (ℕ × ℚ × Bool) :=
  ((a.zip b).zipIdx 1).filterMap fun ((h,g),i) =>
    let q := (Search.bisect (bit h) 2 (-1) 0).lo
    if q = -1 then none else some (i,q,bit g q)

def aPlane := planeKeys true middle
def bPlane := planeKeys true same

theorem keys :
    aPlane = [-1/4,-3/4,-1,-1,0,0] ∧ bPlane = [-1/2,-1/2,-1,-1,0,0] ∧
    planeKeys false middle = bPlane ∧ planeKeys false same = bPlane ∧
    planeKeys true apart = [0,-1,-1,-1,0,0] ∧
    sumKeys middle = [-1/4,-3/4] ∧ sumKeys same = [-1/2,-1/2] ∧
    height (row middle).1 2 = -1 ∧ height (row same).1 2 = -1 := by
  obtain ⟨a,b,c⟩ := measurements
  simp only [aPlane,bPlane,planeKeys,sumKeys,a,b,c]
  decide +kernel

theorem refusal_table :
    failure (gridRead 1) aPlane bPlane = none ∧ failure (gridRead 1) bPlane aPlane = none ∧
    failure (gridRead 2) aPlane bPlane = some (1,-1/2) ∧
    failure (gridRead 2) bPlane aPlane = none ∧
    failure (gridRead 4) aPlane bPlane = some (1,-1/2) ∧
    failure (gridRead 4) bPlane aPlane = some (2,-3/4) ∧
    failure (gridRead 2) (planeKeys false middle) (planeKeys false same) = none ∧
    (gridRead 2).length * aPlane.length = 30 ∧ aPlane.sum = -3 ∧ bPlane.sum = -3 := by
  obtain ⟨a,b,c,d,_⟩ := keys
  rw [c,d,a,b]
  decide +kernel

theorem residue_table :
    twoLayers aPlane = [0,3/4,0,1/4,0,0,0,0,0,1,0,1] ∧
    twoLayers bPlane = [0,1/2,0,1/2,0,0,0,0,0,1,0,1] ∧
    failure (firstRead 1) (twoLayers aPlane) (twoLayers bPlane) = none ∧
    failure (firstRead 1) (twoLayers bPlane) (twoLayers aPlane) = none ∧
    failure (firstRead 2) (twoLayers aPlane) (twoLayers bPlane) = some (2,1/2) ∧
    failure (firstRead 2) (twoLayers bPlane) (twoLayers aPlane) = none ∧
    failure (firstRead 4) (twoLayers aPlane) (twoLayers bPlane) = some (2,1/2) ∧
    failure (firstRead 4) (twoLayers bPlane) (twoLayers aPlane) = some (4,1/4) ∧
    (firstRead 2).length * (twoLayers aPlane).length = 36 := by
  rw [keys.1,keys.2.1]
  decide +kernel

theorem two_rounds :
    2 * aPlane.length = 12 ∧
    questions aPlane bPlane = [(1,-1/2,false),(5,-1/4,true),(6,-1/4,true)] ∧
    questions bPlane aPlane = [(1,-3/4,true),(2,-3/4,false),(5,-1/4,true),(6,-1/4,true)] ∧
    questions (planeKeys false middle) (planeKeys false same) =
      [(1,-3/4,true),(2,-3/4,true),(5,-1/4,true),(6,-1/4,true)] := by
  obtain ⟨a,b,c,d,_⟩ := keys
  rw [c,d,a,b]
  decide +kernel

def miss (v : Finset Point) : ℚ :=
  height ((u ×ˢ v).image (fun p => p.1 + p.2)).card 1 - height v.card 1

theorem containment :
    miss middle = 1/4 ∧ miss same = 0 ∧
    (gridRead 2).length * (sumKeys same).length = 10 ∧
    failure (gridRead 2) (sumKeys same) (sumKeys middle) = none ∧
    failure (gridRead 4) (sumKeys same) (sumKeys middle) = some (2,-3/4) ∧
    questions (sumKeys same) (sumKeys middle) = [(1,-3/4,true),(2,-3/4,false)] := by
  obtain ⟨_,_,_,_,_,e,f,_⟩ := keys
  rw [e,f]
  decide +kernel


end HeightTest.Exercise

noncomputable section
namespace HeightTest.Scalar
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore

def outside : Unary := .move (-1) source
def insidePart : Unary := .cut (t 2) outside source
def combined : Unary := .add (t 2) outside source

theorem simultaneous (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    combined.height A p = (joined 2 1).height A p + 1 ∧
    insidePart.height A p = (fibre 2 1).height A p + 1 := by
  let T := place A p
  have eq : (Word.move (-1) (joined 2 1)).run A p = combined.run A p := by
    change T.scale ((-1 : ℚ) : ℝ) (((source.run A p).map (t 2)) ⊔
      T.scale ((1 : ℚ) : ℝ) (source.run A p)) =
      (T.scale ((-1 : ℚ) : ℝ) (source.run A p)).map (t 2) ⊔ source.run A p
    have s : source.run A p ∈ T.C Unit := source.marked A p
    rw [sup_mem_hs_eq _ (T.map_mem_C _ _ s) (T.scale_mem_C _ _ s),
      map_matrix_eq_units _ _ s, ← single_eq_mul _ _ s]
    norm_num [s_identity s]
  have j : combined.height A p = (joined 2 1).height A p + 1 := by
    have h := Word.offset A p (-1) (joined 2 1)
    change T.logIndex ((Word.move (-1) (joined 2 1)).run A p) = _ at h
    rw [eq] at h
    simpa [Word.height] using h
  have g : combined.height A p + insidePart.height A p = 1 := by
    rw [combined, insidePart, Word.conservation, outside, Word.offset]
    norm_num [source,Word.ground]
  have d := pair_sum A p 2 1
  norm_num at d
  exact ⟨j,by linarith⟩

theorem negative_move (A : ArithmeticGaussianGeometry) :
    insidePart.height A two = 1 ∧ combined.height A two = 0 ∧
    insidePart.height A three = 0 ∧ combined.height A three = 1 := by
  obtain ⟨a,b,c,d⟩ := two_three A
  obtain ⟨e,f⟩ := simultaneous A two
  obtain ⟨g,h⟩ := simultaneous A three
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

end HeightTest.Scalar
