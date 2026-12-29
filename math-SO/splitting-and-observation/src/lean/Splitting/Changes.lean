import Splitting.Instructions

namespace Splitting
open Term

/-- Add one trade to the entire previous presentation. -/
inductive Extra : Term → Term → Prop where
  | original {x y} : x ≃ₛ y → Extra x y
  | new : Extra a (a ◇ a)
  | reverse {x y} : Extra x y → Extra y x
  | chain {x y z} : Extra x y → Extra y z → Extra x z
  | extend {x y s t} : Extra x y → Extra s t → Extra (x ◇ s) (y ◇ t)

theorem extra_neutral : Extra a c := by
  have add : Extra (a ◇ b) (a ◇ a ◇ b) := .extend .new (.original (.refl _))
  exact .reverse (.chain (.original .splitC)
    (.chain add (.original (undo_common a a))))

theorem collapsed (x : Term) : Extra x c := by
  induction x with
  | a => exact extra_neutral
  | b =>
    exact .chain (.original (first_neutral b).symm)
      (.chain (.extend extra_neutral.reverse (.original (.refl _))) (.original Eqv.splitC.symm))
  | c => exact .original (.refl _)
  | join _ _ hu hv => exact .chain (.extend hu hv) (.original cc)

theorem after_change (x y : Term) : Extra x y :=
  (collapsed x).chain (collapsed y).reverse

/-- A history that uses just the exposed trade A ↔ AC. -/
inductive Visit : Term → Term → Prop where
  | expand : Visit a (a ◇ c)
  | contract : Visit (a ◇ c) a

theorem visit_agrees {x y : Term} (e : Visit x y) : x ≃ₛ y := by
  cases e
  · exact .splitA
  · exact Eqv.splitA.symm

inductive Log : Term → List Term → Term → Prop where
  | stay (x) : Log x [] x
  | next {x y z t} : Visit x y → Log y t z → Log x (y :: t) z

theorem end_class {x y t} (h : Log x t y) : x ≃ₛ y := by
  induction h with
  | stay => exact .refl _
  | next e _ ih => exact (visit_agrees e).trans ih

theorem different_visits :
    Log a [] a ∧ Log a [a ◇ c,a] a ∧ ([] : List Term) ≠ [a ◇ c,a] :=
  ⟨.stay a,.next .expand (.next .contract (.stay a)), by intro e; cases e⟩

end Splitting
