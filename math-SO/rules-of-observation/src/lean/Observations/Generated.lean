import Observations.Locality

/-! Extensional finite Boolean closure under permitted side translations.
Only two nonconstant primitive sets are needed in the new language. -/
namespace Observations
variable {α : Type}

inductive Generated (M : Menu α) (P : α → Prop) : (List α → Prop) → Prop where
  | top : Generated M P (fun _ => True)
  | base : Generated M P (Home M)
  | close : Generated M P (UnitRange M)
  | neg {R} : Generated M P R → Generated M P (fun x => ¬R x)
  | both {R S} : Generated M P R → Generated M P S → Generated M P (fun x => R x ∧ S x)
  | shiftBy {w R} : (∀ a ∈ w, P a) → Generated M P R → Generated M P (fun x => R (x ++ w))
  | change {R S} : Generated M P R → (∀ x, R x ↔ S x) → Generated M P S

variable {M : Menu α} {P : α → Prop} {R S : List α → Prop} {m k t : Nat} {q : Query α}

theorem gen_or (r : Generated M P R) (s : Generated M P S) :
    Generated M P (fun x => R x ∨ S x) := by
  refine .change (.neg (.both (.neg r) (.neg s))) ?_
  intro x
  by_cases h : R x <;> simp [h]

theorem gen_value (b : Prop) : Generated M P (fun _ => b) := by
  by_cases h : b
  · exact .change .top fun _ => iff_of_true trivial h
  exact .change (.neg .top) fun _ => iff_of_false (fun g => g trivial) h

theorem gen_case (A : List α → Prop) (g : Generated M P A)
    (hl : Generated M P R) (hr : Generated M P S) :
    Generated M P (fun x => (A x ∧ R x) ∨ (¬ A x ∧ S x)) :=
  gen_or (.both g hl) (.both (.neg g) hr)

theorem from_bits (h : ∀ u v, SameTwo M u v → (R u ↔ R v)) : Generated M P R := by
  let yes (a b : Prop) := ∃ v, (Home M v ↔ a) ∧ (UnitRange M v ↔ b) ∧ R v
  have record (v : List α) : yes (Home M v) (UnitRange M v) ↔ R v := by
    constructor
    · rintro ⟨s,a,b,c⟩
      exact (h s v ⟨a,b⟩).mp c
    exact fun p => ⟨v,Iff.rfl,Iff.rfl,p⟩
  refine .change (gen_case (Home M) .base
    (gen_case (UnitRange M) .close (gen_value (yes True True)) (gen_value (yes True False)))
    (gen_case (UnitRange M) .close (gen_value (yes False True)) (gen_value (yes False False)))) ?_
  intro x
  apply Iff.trans _ (record x)
  by_cases l : Home M x <;> by_cases r : UnitRange M x <;> simp [l,r]

/-- The proof works simultaneously at every fixed level above activation.
A move adding markers can call the induction hypothesis at a higher level. -/
theorem generated_at (hm : 2 ≤ m) (a : Allowed P k t q) (b : k ≤ m+3) (M : Menu α)
    (c : Nat) (lc : m ≤ c) :
    Generated M P (fun u => Yes M m q (atLevel c (by omega) u)) := by
  induction a generalizing c with
  | top => exact .top
  | neg _ i => exact .neg (i b c lc)
  | both _ _ i j => exact .both (i b c lc) (j b c lc)
  | move d w e _ i => exact .shiftBy e (i b (c+d) (by omega))
  | raise _ _ _ i => exact i (by omega) c lc
  | parts f g _ _ =>
    apply from_bits
    intro u v h
    exact split_local f g b lc rfl h

end Observations
