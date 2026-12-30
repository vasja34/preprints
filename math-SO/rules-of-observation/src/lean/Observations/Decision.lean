import Observations.Ground

/-! The two searches are independent only in the truth value requested.
Within each search, one joint interpretation is used for every occurrence. -/
namespace Observations.Ground
open Signed

def passes (p q : Formula) (b : Bool) (s : List Box) :=
  valueOf (extend s) p && (valueOf (extend s) q == b)

def witness (p q : Formula) (b : Bool) :=
  (fillings (boxes p q)).find? (passes p q b)

def possible (p q : Formula) (b : Bool) :=
  ∃ f, ValidTests f ∧ valueOf f p = true ∧ valueOf f q = b

variable {p q : Formula} {b : Bool} {s : List Box}

theorem witness_sound (e : witness p q b = some s) :
    ValidTests (extend s) ∧ valueOf (extend s) p = true ∧ valueOf (extend s) q = b := by
  have f := List.find?_some e
  exact ⟨total_extension s,by simpa [passes] using f⟩

theorem witness_complete (h : possible p q b) : witness p q b ≠ none := by
  rintro e
  obtain ⟨f,g,a,d⟩ := h
  have r := List.find?_eq_none.mp e _ (covers_filling f (boxes p q))
  apply r
  have u (k) (v : k ∈ used p) : k ∈ boxes p q :=
    (distinct_mem _ _).mpr (List.mem_append_left _ v)
  have w (k) (v : k ∈ used q) : k ∈ boxes p q :=
    (distinct_mem _ _).mpr (List.mem_append_right _ v)
  rw [passes,faithful_on f g _ _ u,faithful_on f g _ _ w,a,d]; simp

theorem decision (p q : Formula) (b : Bool) : witness p q b ≠ none ↔ possible p q b := by
  refine ⟨fun e => ?_,witness_complete⟩
  cases z : witness p q b with
  | none => exact False.elim (e z)
  | some s => exact ⟨extend s,witness_sound z⟩

theorem all_premises (ps : List Formula) (q : Formula) (b : Bool) :
    witness (premise ps) q b ≠ none ↔
      ∃ f, ValidTests f ∧ (∀ p ∈ ps, valueOf f p = true) ∧ valueOf f q = b := by
  rw [decision]
  simp only [possible,premise_iff]

theorem inconsistent (p q : Formula) :
    witness p q false = none ∧ witness p q true = none ↔
    ¬∃ f, ValidTests f ∧ valueOf f p = true := by
  constructor
  · rintro ⟨h,g⟩ ⟨f,l,v⟩
    have w := witness_complete (p:=p) (q:=q) (b:=valueOf f q) ⟨f,l,v,rfl⟩
    cases eq : valueOf f q <;> simp_all
  intro h
  have g (b : Bool) : witness p q b = none := by
    apply Classical.byContradiction
    intro l
    obtain ⟨f,e,z,_⟩ := (decision p q b).mp l
    exact h ⟨f,e,z⟩
  exact ⟨g _,g _⟩

theorem forced (p q : Formula) (b : Bool) :
    witness p q b ≠ none ∧ witness p q (!b) = none ↔
    (∃ f, ValidTests f ∧ valueOf f p = true) ∧
      (∀ f, ValidTests f → valueOf f p = true → valueOf f q = b) := by
  constructor
  · rintro ⟨a,g⟩
    obtain ⟨f,e,z,_⟩ := (decision p q b).mp a
    refine ⟨⟨f,e,z⟩,?_⟩
    intro u h r
    by_cases v : valueOf u q = b
    · exact v
    have l : valueOf u q = !b := by cases w : valueOf u q <;> cases b <;> simp_all
    exact False.elim (witness_complete ⟨u,h,r,l⟩ g)
  rintro ⟨⟨f,h,a⟩,g⟩
  refine ⟨witness_complete ⟨f,h,a,g _ h a⟩,?_⟩
  apply Classical.byContradiction
  intro d
  obtain ⟨u,e,z,v⟩ := (decision p q (!b)).mp d
  have := (g u e z).symm.trans v
  cases b <;> cases this

def compareMarks (x y : Term) := sameValue (.report 0 (.given x)) (.report 0 (.given y))

def testCase (q : Formula) :=
  let p := compareMarks .a .b
  ((witness p q true).isSome,(witness p q false).isSome)

theorem three_outcomes :
    testCase (compareMarks (.a ◇ .c) (.b ◇ .c)) = (true,false) ∧
    testCase (compareMarks (.a ◇ .b) (.b ◇ .b)) = (true,true) ∧
    witness (.both (compareMarks .a .b) (.neg (compareMarks (.a ◇ .b) .c))) .truth true = none ∧
    witness (.both (compareMarks .a .b) (.neg (compareMarks (.a ◇ .b) .c))) .truth false = none ∧
    (witness .truth .truth true).isSome = true := by decide

end Observations.Ground
