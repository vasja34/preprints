import Mathlib.Data.Fintype.Card

namespace Codon
variable {X Y R : Type} (c : X → X) (f : X → Y)

/-- thm:partner|An ordered pair of the present and partner responses -/
def Both (x : X) := (f x,f (c x))

/-- thm:partner|A sufficient report permits evaluation of the response and of the partner report -/
def Enough (r : X → R) :=
  (∀ x y, r x = r y → f x = f y) ∧ (∀ x y, r x = r y → r (c x) = r (c y))

/-- thm:partner|The supplied involution acts by reversing the ordered pair -/
theorem reverse_pair (inv : ∀ x, c (c x) = x) (x : X) :
    Both c f (c x) = (Both c f x).swap := by simp [Both, inv]

/-- thm:partner|The ordered pair is itself an admissible report -/
theorem enough_pair (inv : ∀ x, c (c x) = x) : Enough c f (Both c f) := by
  refine ⟨fun _ _ e => congrArg Prod.fst e, ?_⟩
  intro x y h
  rw [reverse_pair c f inv, reverse_pair c f inv, h]

/-- thm:partner|All sufficient reports refine the pair on the attained values -/
theorem coarsest (r : X → R) (h : Enough c f r) (x y : X) (e : r x = r y) :
    Both c f x = Both c f y := Prod.ext (h.1 _ _ e) (h.1 _ _ (h.2 _ _ e))

/-- thm:partner|Partners giving different responses force a split -/
theorem forced_split (r : X → R) (h : Enough c f r) (x y : X)
    (d : f (c x) ≠ f (c y)) : r x ≠ r y :=
  fun e => d (h.1 _ _ (h.2 _ _ e))

/-- thm:partner|A two-edge path permits precisely these four directions as an upper list -/
theorem path_list (a b d : Y) (x : X)
    (h : (f x = a ∧ (f (c x) = b ∨ f (c x) = d)) ∨
         ((f x = b ∨ f x = d) ∧ f (c x) = a)) :
    Both c f x = (a,b) ∨ Both c f x = (a,d) ∨ Both c f x = (b,a) ∨ Both c f x = (d,a) := by
  rcases h with ⟨u,v|v⟩ | ⟨u|u,v⟩ <;> simp [Both,u,v]

/-- thm:partner|Both reverse orientations of the two witnessed edges are attained -/
theorem path_back (inv : ∀ x, c (c x) = x) (a b d : Y) (x y : X)
    (p : Both c f x = (a,b)) (q : Both c f y = (a,d)) :
    Both c f (c x) = (b,a) ∧ Both c f (c y) = (d,a) := by
  rw [reverse_pair c f inv, reverse_pair c f inv,p,q]
  exact ⟨rfl,rfl⟩

/-- thm:partner|The four endpoint pairs are distinct when the vertices are distinct -/
theorem path_distinct (a b d : Y) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    (a,b) ≠ (a,d) ∧ (a,b) ≠ (b,a) ∧ (a,b) ≠ (d,a) ∧
    (a,d) ≠ (b,a) ∧ (a,d) ≠ (d,a) ∧ (b,a) ≠ (d,a) := by
  simp [ab,ad,bd]
end Codon
