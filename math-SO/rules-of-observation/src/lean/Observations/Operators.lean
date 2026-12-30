import Observations.Runs

/-! Coefficients and comparison of nested actions. -/
namespace Observations.Signed
open Term Form Run

def law (d x y : Term) := act d (act x y)

theorem observe_mark (d : Term) : law d a a = d := act_mark _

theorem same_order {f g : Term → Term} (hf : AddMap f) (hg : AddMap g) (x : Term) :
    f (g x) ≃ₛ g (f x) := by
  calc
    f (g x) ≃ₛ act (f a) (g x) := represent hf _
    _ ≃ₛ act (f a) (act (g a) x) := change_data _ (represent hg _)
    _ ≃ₛ act (act (f a) (g a)) x := (nesting_action _ _ _).symm
    _ ≃ₛ act (act (g a) (f a)) x := change_code (interchange _ _) _
    _ ≃ₛ g (f x) := (nesting_action _ _ _).trans
      ((change_data _ (represent hf _).symm).trans (represent hg _).symm)

def UnitAt (f : Term → Term → Term) (u : Term) : Prop :=
  ∀ x, f u x ≃ₛ x ∧ f x u ≃ₛ x

def HasUnit (d : Term) : Prop := ∃ u, UnitAt (law d) u

theorem unit_test (d u : Term) : UnitAt (law d) u ↔ act d u ≃ₛ a := by
  constructor
  · intro h
    have eq : act d (act u a) ≃ₛ a := (h a).1
    rwa [act_mark] at eq
  · intro eq x
    have l : law d u x ≃ₛ x :=
      (nesting_action d u x).symm.trans (change_code eq x)
    exact ⟨l,(change_data d (interchange x u)).trans l⟩

def gap (x y : Term) := x ◇ mirror y

theorem offset_zero (u v : Term) : gap u v ≃ₛ c ↔ u ≃ₛ v :=
  ⟨fun e => cancel (e.trans (opposite v).symm),
   fun e => (Eqv.pair e (.refl _)).trans (opposite v)⟩

theorem gap_chain (u v w : Term) : gap u v ◇ gap v w ≃ₛ gap u w := by
  have t : gap u v ◇ v ≃ₛ u :=
    (Eqv.assoc _ _ _).trans ((Eqv.pair (.refl _) ((Eqv.swap _ _).trans
      (opposite v))).trans (neutral u))
  exact (Eqv.assoc _ _ _).symm.trans (.pair t (.refl _))

def Distinct (l : List Term) := l.Pairwise (fun u v => ¬ u ≃ₛ v)

end Observations.Signed
