import Splitting.Runs

/-! Products are required to distribute in each argument. -/
namespace Splitting
open Term

def Bi (f : Term → Term → Term) : Prop :=
  (∀ x, AddMap (f x)) ∧ ∀ y, AddMap (fun x => f x y)

def law (d x y : Term) := act d (act x y)

theorem compose_add {f g : Term → Term} (hf : AddMap f) (hg : AddMap g) :
    AddMap (fun x => f (g x)) :=
  ⟨fun _ _ h => hf.1 _ _ (hg.1 _ _ h),
   fun _ _ => (hf.1 _ _ (hg.2 _ _)).trans (hf.2 _ _)⟩

theorem code_add (y : Term) : AddMap (fun x => act x y) :=
  ⟨fun _ _ h => change_code h y, fun _ _ => .refl _⟩

theorem bilinear (d : Term) : Bi (law d) :=
  ⟨fun x => compose_add (f:=act d) (g:=act x) (lawful d) (lawful x),
   fun y => compose_add (f:=act d) (g:=fun x => act x y) (lawful d) (code_add y)⟩

theorem classify {f : Term → Term → Term} (hf : Bi f) (x y : Term) :
    f x y ≃ₛ law (f a a) x y :=
  (represent (hf.1 x) y).trans
    ((change_code (represent (hf.2 a) x) y).trans (nesting_action _ _ _))

theorem observe_mark (d : Term) : law d a a = d := act_mark _

theorem coefficient_iff {f g : Term → Term → Term} (hf : Bi f) (hg : Bi g) :
    (∀ x y, f x y ≃ₛ g x y) ↔ f a a ≃ₛ g a a := by
  refine ⟨fun h => h a a, fun h x y => ?_⟩
  exact (classify hf _ _).trans ((change_code h _).trans (classify hg _ _).symm)

theorem symmetric {f : Term → Term → Term} (hf : Bi f) (x y : Term) :
    f x y ≃ₛ f y x :=
  (classify hf _ _).trans ((change_data _ (interchange _ _)).trans (classify hf _ _).symm)

theorem same_order {f g : Term → Term} (hf : AddMap f) (hg : AddMap g) (x : Term) :
    f (g x) ≃ₛ g (f x) := by
  calc
    f (g x) ≃ₛ act (f a) (g x) := represent hf _
    _ ≃ₛ act (f a) (act (g a) x) := change_data _ (represent hg _)
    _ ≃ₛ act (act (f a) (g a)) x := (nesting_action _ _ _).symm
    _ ≃ₛ act (act (g a) (f a)) x := change_code (interchange _ _) _
    _ ≃ₛ g (f x) := (nesting_action _ _ _).trans
      ((change_data _ (represent hf _).symm).trans (represent hg _).symm)

theorem reassociate {f : Term → Term → Term} (hf : Bi f) (x y z : Term) :
    f (f x y) z ≃ₛ f x (f y z) := same_order (hf.2 z) (hf.1 x) y

def UnitAt (f : Term → Term → Term) (u : Term) : Prop :=
  ∀ x, f u x ≃ₛ x ∧ f x u ≃ₛ x

theorem test_unit {f : Term → Term → Term} (hf : Bi f) (u : Term) :
    UnitAt f u ↔ act (f a a) u ≃ₛ a := by
  constructor
  · intro h
    exact (represent (hf.2 a) u).symm.trans (h a).1
  · intro h x
    have e : f u a ≃ₛ a := (represent (hf.2 a) u).trans h
    have l : f u x ≃ₛ x := (represent (hf.1 u) x).trans (change_code e _)
    exact ⟨l, (symmetric hf _ _).trans l⟩

theorem unit_choices {f : Term → Term → Term} (hf : Bi f) (u : Term) :
    UnitAt f u ↔ (f a a ≃ₛ a ∧ u ≃ₛ a) ∨ (f a a ≃ₛ b ∧ u ≃ₛ b) :=
  (test_unit hf _).trans (build_mark _ _)

theorem two_units : UnitAt (law a) a ∧ UnitAt (law b) b ∧
    ¬ (∀ x y, law a x y ≃ₛ law b x y) := by
  refine ⟨(unit_choices (bilinear _) _).mpr (.inl ⟨.refl _,.refl _⟩),
    (unit_choices (bilinear _) _).mpr (.inr ⟨.refl _,.refl _⟩), ?_⟩
  exact fun h => distinct_letters.1 (h a a)

theorem unital {f : Term → Term → Term} (hf : Bi f) :
    (∃ u, UnitAt f u) ↔ (∀ x y, f x y ≃ₛ law a x y) ∨ (∀ x y, f x y ≃ₛ law b x y) := by
  rw [coefficient_iff hf (bilinear a),coefficient_iff hf (bilinear b),observe_mark,observe_mark]
  constructor
  · rintro ⟨u,h⟩
    exact ((unit_choices hf u).mp h).imp And.left And.left
  · rintro (h | h)
    · exact ⟨a, (unit_choices hf _).mpr (.inl ⟨h,.refl _⟩)⟩
    · exact ⟨b, (unit_choices hf _).mpr (.inr ⟨h,.refl _⟩)⟩

theorem reflected_inputs {f : Term → Term → Term} (hf : Bi f) (x y : Term) :
    f (mirror x) (mirror y) ≃ₛ f x y :=
  (classify hf _ _).trans ((change_data _ (two_flips x y)).trans (classify hf _ _).symm)

theorem reflect_law (d x y : Term) :
    mirror (law d (mirror x) (mirror y)) ≃ₛ law (mirror d) x y :=
  (mirror_congr (reflected_inputs (bilinear d) _ _)).trans (acted_mirror _ _).symm

theorem fixed_table {f : Term → Term → Term} (hf : Bi f) :
    (∀ x y, mirror (f (mirror x) (mirror y)) ≃ₛ f x y) ↔ (∀ x y, f x y ≃ₛ c) := by
  constructor
  · intro h x y
    exact (fixed _).mp ((h x y).symm.trans (mirror_congr (reflected_inputs hf _ _)))
  · intro h x y
    exact (mirror_congr (h _ _)).trans (h x y).symm

theorem no_fixed_unit {f : Term → Term → Term} (hf : Bi f)
    (inv : ∀ x y, mirror (f (mirror x) (mirror y)) ≃ₛ f x y) :
    ¬ ∃ u, UnitAt f u := by
  rintro ⟨u,h⟩
  exact distinct_letters.2.2 ((h a).1.symm.trans ((fixed_table hf).mp inv u a))

theorem same_triple (x y z : Term) :
    law b (law b x y) z ≃ₛ law a (law a x y) z := by
  change mirror (act (mirror (act x y)) z) ≃ₛ act (act x y) z
  have h := mirror_congr (acted_mirror (act x y) z)
  rwa [reverse_twice] at h

end Splitting
