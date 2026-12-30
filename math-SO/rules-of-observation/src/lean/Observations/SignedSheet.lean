import Observations.Records
import Observations.Instructions

/-! The three named declarations in the generic calculus. This bridge
allows direct use of the carried normal-form and action proofs. -/
namespace Observations.Signed
open Term


inductive Letter where
  | first
  | second
  | idle

open Letter
abbrev Paper := Deduction.Term Letter

inductive Sheet : Letter → Paper → Prop where
  | one : Sheet first (.add (.piece first) (.piece idle))
  | two : Sheet second (.add (.piece second) (.piece idle))
  | three : Sheet idle (.add (.piece first) (.piece second))

def readTerm : Paper → Term
  | .piece first => a
  | .piece second => b
  | .piece idle => c
  | .add x y => readTerm x ◇ readTerm y

def writeTerm : Term → Paper
  | a => .piece first
  | b => .piece second
  | c => .piece idle
  | u ◇ v => .add (writeTerm u) (writeTerm v)

theorem read_write (t : Term) : readTerm (writeTerm t) = t := by
  induction t <;> simp_all [readTerm,writeTerm]

theorem write_read (t : Paper) : writeTerm (readTerm t) = t := by
  induction t with
  | piece x => cases x <;> rfl
  | add _ _ i j => simp only [readTerm,writeTerm,i,j]

theorem read_derive {x y} (h : Deduction.Derive Sheet x y) : readTerm x ≃ₛ readTerm y := by
  induction h with
  | same => exact .refl _
  | back _ i => exact i.symm
  | chain _ _ i j => exact i.trans j
  | wrap k _ i =>
    induction k with
    | hole => exact i
    | left _ _ g => exact .pair g (.refl _)
    | right _ _ g => exact .pair (.refl _) g
  | base e =>
    cases e with
    | exchange => exact .swap _ _
    | group => exact .assoc _ _ _
    | split h =>
      cases h with
      | one => exact .splitA
      | two => exact .splitB
      | three => exact .splitC

theorem write_derive {x y} (h : x ≃ₛ y) : Deduction.Derive Sheet (writeTerm x) (writeTerm y) := by
  induction h with
  | refl => exact .same _
  | symm _ i => exact .back i
  | trans _ _ i j => exact .chain i j
  | pair _ _ i j =>
    exact .chain (.wrap (.left .hole _) i) (.wrap (.right _ .hole) j)
  | swap => exact .base (.exchange _ _)
  | assoc => exact .base (.group _ _ _)
  | splitA => exact .base (.split .one)
  | splitB => exact .base (.split .two)
  | splitC => exact .base (.split .three)

theorem signed_bridge (x y : Paper) :
    Deduction.Derive Sheet x y ↔ readTerm x ≃ₛ readTerm y := by
  refine ⟨read_derive,fun e => ?_⟩
  simpa only [write_read] using write_derive e

def Lit (t : Paper) := readTerm t ≃ₛ c

theorem lit_respects {x y} (e : Deduction.Derive Sheet x y) : Deduction.Tie Lit x y :=
  propext ⟨fun h => (read_derive e).symm.trans h,fun h => (read_derive e).trans h⟩

theorem refined (x y : Paper) :
    Deduction.After (Deduction.Tie Lit) x y ↔ Deduction.Derive Sheet x y := by
  refine ⟨fun h => ?_,Deduction.after_structural lit_respects⟩
  have p := h (.left .hole (writeTerm (mirror (readTerm x))))
  change (readTerm x ◇ readTerm (writeTerm (mirror (readTerm x))) ≃ₛ c) =
    (readTerm y ◇ readTerm (writeTerm (mirror (readTerm x))) ≃ₛ c) at p
  rw [read_write] at p
  have q := (Iff.of_eq p).mp (opposite (readTerm x))
  exact (signed_bridge x y).mpr (cancel ((opposite _).trans q.symm))

theorem joined_tie : Deduction.Tie Lit (.piece first) (.add (.piece first) (.piece first)) := by
  apply propext
  exact iff_of_false distinct_letters.2.2 (by
    change ¬(a ◇ a ≃ₛ c)
    rw [normal_iff]; decide)

theorem forgotten_one : Deduction.Forget (Deduction.Tie Lit) (.piece idle) (.piece first) := by
  have p := Deduction.Forget.left (.piece second) (.tie joined_tie)
  refine .chain (.tie (lit_respects (.base (.split .three)))) (.chain p (.tie (lit_respects ?_)))
  exact .chain (.base (.group _ _ _))
    (.chain (.wrap (.right (.piece first) .hole) (.back (.base (.split .three))))
      (.back (.base (.split .one))))

theorem forgotten (x y : Paper) : Deduction.Forget (Deduction.Tie Lit) x y := by
  have all (z : Paper) : Deduction.Forget (Deduction.Tie Lit) (.piece idle) z := by
    by_cases p : Lit z
    · exact .tie (propext (iff_of_true (Eqv.refl c) p))
    exact .chain forgotten_one (.tie (propext (iff_of_false distinct_letters.2.2 p)))
  exact .chain (.back (all x)) (all y)

theorem not_stable : ¬Deduction.Stable (Deduction.Tie Lit) := by
  intro u
  have h := Deduction.largest u (fun d => d) joined_tie
  have g := (refined _ _).mp h
  exact distinct_letters.2.1 (read_derive g)

end Observations.Signed
