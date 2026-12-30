import Observations.Identities

/-! A fixed name keeps its object as the coefficient changes. -/
namespace Observations.Signed
open Term Form Run

variable {V : Type}

/- Fixed assemblies as parameters. The syntax uses a separate sort of leaves
   for names whose meanings are fixed throughout the universal comparison. -/
def productCount : SheetExpr V → Nat
  | .var _ | .zero => 0
  | .pair p q => productCount p + productCount q
  | .bar p => productCount p
  | .prod p q => 1 + (productCount p + productCount q)

theorem coefficient_degree (X : V → Term) (p : SheetExpr V) :
    DegreeAtMost (productCount p) (fun z => interpret z X p) := by
  induction p with
  | var i => exact degree_constant _ _
  | zero => exact degree_constant _ _
  | pair p q hp hq =>
    exact degree_join (degree_weaken hp (Nat.le_add_right _ _))
      (degree_weaken hq (Nat.le_add_left _ _))
  | bar _ hp => exact degree_mirror hp
  | prod _ _ hp hq =>
    have bound := degree_product degree_variable (degree_product hp hq)
    exact bound

def NamedIdentity (d : Term) (p q : SheetExpr (V ⊕ Term)) : Prop :=
  ∀ X : V → Term, interpret d (Sum.elim X id) p ≃ₛ interpret d (Sum.elim X id) q

/-- If a named equation holds at more inequivalent coefficients than the
    larger product count, it holds at every coefficient, including C. -/
theorem named_identity_bound {L : List Term} (p q : SheetExpr (V ⊕ Term))
    (sep : Distinct L) (enough : max (productCount p) (productCount q) < L.length)
    (valid : ∀ z ∈ L, NamedIdentity z p q) : ∀ z, NamedIdentity z p q := by
  intro z X
  let Y := Sum.elim X (id : Term → Term)
  have degree : DegreeAtMost (max (productCount p) (productCount q))
      (fun t => gap (interpret t Y p) (interpret t Y q)) :=
    degree_join (degree_weaken (coefficient_degree Y p) (Nat.le_max_left _ _))
      (degree_weaken (degree_mirror (coefficient_degree Y q)) (Nat.le_max_right _ _))
  have roots := enough_roots degree sep enough
    (fun t ht => (offset_zero _ _).mpr (valid t ht X))
  exact (offset_zero _ _).mp (roots z)

/-- One product and one fixed parameter can isolate a single coefficient. -/
theorem named_mark (d : Term) :
    NamedIdentity (V := Empty) d
      (.prod (.var (.inr a)) (.var (.inr a))) (.var (.inr a)) ↔ d ≃ₛ a := by
  constructor
  · intro valid
    have eq : law d a a ≃ₛ a := valid Empty.elim
    rw [observe_mark] at eq
    exact eq
  · intro eq _
    change law d a a ≃ₛ a
    rw [observe_mark]
    exact eq

end Observations.Signed
