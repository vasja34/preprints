module

public import UnaryHeights.Finite.Counting
public import UnaryHeights.Finite.Search

@[expose] public section

/-! Coordinate subsets in four binary positions. We use explicit lists of
points, so that image size and fibre size are checked separately. -/

namespace HeightTest.Exercise

abbrev Point := Fin 2 × Fin 2 × Fin 2 × Fin 2
def u : Finset Point := {(0,0,0,0), (1,0,0,0), (0,1,0,0), (1,1,0,0)}
def same := u
def middle : Finset Point := {(0,0,0,0), (0,1,0,0), (0,0,1,0), (0,1,1,0)}
def apart : Finset Point := {(0,0,0,0), (0,0,1,0), (0,0,0,1), (0,0,1,1)}

def change (v : Finset Point) := (u ×ˢ v).image (fun p => (p.1, p.1 + p.2))

def row (v : Finset Point) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let c := change v
  (c.card, (c.image Prod.snd).card, ((c.filter (fun p => p.2 = 0)).image Prod.fst).card,
    (c.image Prod.fst).card, ((c.filter (fun p => p.1 = 0)).image Prod.snd).card,
    ((u ×ˢ v).image (fun p => p.1 + p.2)).card, (u ∩ v).card)

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem measurements :
    row apart = (16,16,1,4,4,16,1) ∧ row middle = (16,8,2,4,4,8,2) ∧
    row same = (16,4,4,4,4,4,4) := by
  decide +kernel

def length (s : ℕ) : ℚ := (Nat.log 2 s : ℚ) / 4
def height (s d : ℕ) := length s - (d : ℚ)
def bit (r q : ℚ) : Bool := decide (q < r)
def profile (r : ℚ) (k : ℕ) : List Bool :=
  (List.range (2*k+1)).map (fun j => bit r (((j : ℚ) - k)/k))

theorem readings :
    height 16 2 = -1 ∧ height 16 1 = 0 ∧ height 1 1 = -1 ∧
    height 8 1 = -1/4 ∧ height 2 1 = -3/4 ∧ height 4 1 = -1/2 ∧
    height 8 1 + height 2 1 = height 4 1 + height 4 1 ∧
    profile (height 8 1) 1 = profile (height 4 1) 1 ∧
    profile (height 2 1) 1 = profile (height 4 1) 1 ∧
    profile (height 8 1) 2 = [true,true,false,false,false] ∧
    profile (height 2 1) 2 = [true,false,false,false,false] ∧
    profile (height 4 1) 2 = [true,false,false,false,false] ∧
    bit (height 4 1) (-3/4) = true ∧ bit (height 2 1) (-3/4) = false := by
  decide +kernel

theorem search_steps :
    (Search.bisect (bit (height 8 1)) 2 (-1) 0).log = [(-1/2,true),(-1/4,false)] ∧
    (Search.bisect (bit (height 2 1)) 2 (-1) 0).log = [(-1/2,false),(-3/4,false)] ∧
    (Search.bisect (bit (height 4 1)) 2 (-1) 0).log = [(-1/2,false),(-3/4,true)] ∧
    (Search.bisect (bit (height 1 1)) 2 (-1) 0).log = [(-1/2,false),(-3/4,false)] ∧
    (Search.bisect (bit (height 16 1)) 2 (-1) 0).log = [(-1/2,true),(-1/4,true)] := by
  decide +kernel

/-- A closed error bar is informative only if it lies on one side of the strict test. -/
theorem uncertainty {lo hi q : ℚ} (valid : lo ≤ hi) :
    ((∀ v ∈ Set.Icc lo hi, q < v) ↔ q < lo) ∧
    ((∀ v ∈ Set.Icc lo hi, ¬ q < v) ↔ hi ≤ q) ∧
    (lo ≤ q → q < hi → ∃ x ∈ Set.Icc lo hi, ∃ y ∈ Set.Icc lo hi, ¬ q < x ∧ q < y) := by
  refine ⟨⟨fun h => h lo ⟨le_rfl,valid⟩, fun h _ a => h.trans_le a.1⟩, ?_, ?_⟩
  · exact ⟨fun h => not_lt.mp (h hi ⟨valid,le_rfl⟩), fun h _ a => not_lt.mpr (a.2.trans h)⟩
  · exact fun l r => ⟨lo,⟨le_rfl,valid⟩,hi,⟨valid,le_rfl⟩,not_lt.mpr l,r⟩

end HeightTest.Exercise
