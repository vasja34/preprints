module

public import UnaryHeights.Finite.Counting

@[expose] public section

/-! Finite diagrams for the reading exercises. These are sets and weighted
chains. No diagram in this file is asserted to be an arithmetic model. -/

namespace HeightTest.Picture
open HeightTest.Counting

abbrev Plane := Fin 2 × Fin 2
abbrev Line := Finset Plane

def origin : Line := {(0, 0)}
def plane : Line := {(0, 0), (1, 0), (0, 1), (1, 1)}
def diagonal : Line := {(0, 0), (1, 1)}
def along (x y : Line) : Line := (x ×ˢ y).image (fun z => z.1 + z.2)
def equalityLine : Line := plane.filter (fun z => z.1 - z.2 = 0)
def axesOnly : Finset Line := {east, north}
def first : Finset Line := {east, north, origin, plane}
def whole : Finset Line := {east, north, origin, plane, diagonal}

def step (s : Finset Line) : Finset Line :=
  s ∪ ((s ×ˢ s).image (fun z => along z.1 z.2)) ∪
    ((s ×ˢ s).image (fun z => z.1 ∩ z.2)) ∪
    (if origin ∈ s then {equalityLine} else ∅)

theorem two_axes :
    along east north = plane ∧ east ∩ north = origin ∧ equalityLine = diagonal ∧
    step axesOnly = first ∧ whole.erase diagonal = first := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem returns : step first = whole ∧ step whole = whole := by
  decide +kernel

/-- A directed index on three levels, with consecutive lengths 1 and b. -/
def price (b : ℕ) (i : Fin 3) : ℕ := if i = 2 then 1+b else i.val
def charge (b : ℕ) (i j : Fin 3) := price b i - price b j
def checks (b : ℕ) := ∀ i j : Fin 3, charge 1 i j = charge b i j

theorem arrows :
    checks 1 ∧ ¬ checks 2 ∧ charge 1 2 1 = 1 ∧ charge 2 2 1 = 2 ∧
    charge 1 1 2 = 0 ∧ charge 2 1 2 = 0 ∧
    (id (1 : Fin 3) ≠ 2) ∧ (∀ i j : Fin 3, id i ≤ id j ↔ i ≤ j) := by
  unfold checks
  decide +kernel

/-- Section reflection needs a source in the covered part. -/
theorem reflection {α : Type} {s u : Set α} (h : s ⊆ u) (t : Set α) :
    s ∩ u ⊆ t ∩ u ↔ s ⊆ t :=
  ⟨fun f _ a => (f ⟨a,h a⟩).1, fun f _ a => ⟨f a.1,a.2⟩⟩

def marked : Finset (Fin 3) := {0, 1}

theorem missed :
    ({2} : Finset (Fin 3)) ∩ marked ⊆ ∅ ∩ marked ∧
    ¬({2} : Finset (Fin 3)) ⊆ ∅ := by
  decide

def forget (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

theorem repeated :
    Function.Surjective forget ∧
    (∀ x y : Set (Fin 2), forget ⁻¹' x ⊆ forget ⁻¹' y ↔ x ⊆ y) ∧
    ¬Nonempty (Fin 3 ≃ Fin 2) := by
  have onto : Function.Surjective forget := by unfold Function.Surjective; decide
  refine ⟨onto, fun x y => ⟨?_, fun h _ a => h a⟩, ?_⟩
  · intro h i hi
    obtain ⟨j,rfl⟩ := onto i
    exact h hi
  · rintro ⟨e⟩
    simpa using Fintype.card_congr e

/-- Successive kernel sizes for the rows x+y, x-y, 2y. -/
def sizes (p : ℕ) [NeZero p] (s : Finset (Fin p × Fin p)) : ℕ × ℕ × ℕ × ℕ :=
  let a := s.filter (fun v => v.1 + v.2 = 0)
  let b := a.filter (fun v => v.1 - v.2 = 0)
  let c := b.filter (fun v => 2*v.2 = 0)
  (s.card, a.card, b.card, c.card)

theorem at_places :
    sizes 2 plane = (4,2,2,2) ∧
    sizes 3 {(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1), (2,2)} = (9,3,1,1) := by
  decide +kernel

end HeightTest.Picture
