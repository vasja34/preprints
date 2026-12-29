import Splitting.Rules

/-! The internal action. Arithmetic values play no part here. -/
namespace Splitting
open Term Form Run

def mirror : Term → Term
  | a => b
  | b => a
  | c => c
  | x ◇ y => mirror x ◇ mirror y

theorem reverse_twice (x : Term) : mirror (mirror x) = x := by
  induction x <;> simp_all [mirror]

theorem shuffle (s t u v : Term) : (s ◇ t) ◇ (u ◇ v) ≃ₛ (s ◇ u) ◇ (t ◇ v) := by
  have ht : t ◇ (u ◇ v) ≃ₛ u ◇ (t ◇ v) :=
    (Eqv.assoc _ _ _).symm.trans
      ((Eqv.pair (.swap _ _) (.refl _)).trans (.assoc _ _ _))
  exact (Eqv.assoc _ _ _).trans ((Eqv.pair (.refl _) ht).trans (Eqv.assoc _ _ _).symm)

theorem opposite (x : Term) : x ◇ mirror x ≃ₛ c := by
  induction x with
  | a => exact Eqv.splitC.symm
  | b => exact (Eqv.swap b a).trans Eqv.splitC.symm
  | c => exact cc
  | join x y hx hy => exact (shuffle x y _ _).trans ((Eqv.pair hx hy).trans cc)

theorem first_neutral (x : Term) : c ◇ x ≃ₛ x :=
  (Eqv.swap _ _).trans (neutral x)

theorem undo_common (x z : Term) : x ◇ z ◇ mirror z ≃ₛ x :=
  (Eqv.assoc _ _ _).trans ((Eqv.pair (.refl _) (opposite z)).trans (neutral _))

theorem cancel {x y z : Term} (h : x ◇ z ≃ₛ y ◇ z) : x ≃ₛ y :=
  (undo_common x z).symm.trans ((Eqv.pair h (.refl _)).trans (undo_common y z))

theorem inverse_unique {x y : Term} (h : x ◇ y ≃ₛ c) : y ≃ₛ mirror x :=
  cancel ((Eqv.swap y x).trans (h.trans ((opposite x).symm.trans (.swap _ _))))

theorem mirror_congr {x y : Term} (h : x ≃ₛ y) : mirror x ≃ₛ mirror y :=
  inverse_unique ((Eqv.pair h.symm (.refl _)).trans (opposite x))

def act : Term → Term → Term
  | a, x => x
  | b, x => mirror x
  | c, _ => c
  | p ◇ q, x => act p x ◇ act q x

theorem change_code {p q : Term} (h : p ≃ₛ q) (x : Term) : act p x ≃ₛ act q x := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | pair _ _ ih jh => exact .pair ih jh
  | swap => exact .swap _ _
  | assoc => exact .assoc _ _ _
  | splitA => exact (neutral x).symm
  | splitB => exact (neutral (mirror x)).symm
  | splitC => exact (opposite x).symm

theorem change_data (p : Term) {x y : Term} (h : x ≃ₛ y) : act p x ≃ₛ act p y := by
  induction p with
  | a => exact h
  | b => exact mirror_congr h
  | c => exact .refl _
  | join _ _ ih jh => exact .pair ih jh

theorem join_data (p x y : Term) : act p (x ◇ y) ≃ₛ act p x ◇ act p y := by
  induction p with
  | a | b => exact .refl _
  | c => exact cc.symm
  | join u v hu hv => exact (Eqv.pair hu hv).trans (shuffle _ _ _ _)

theorem act_mark (p : Term) : act p a = p := by
  induction p <;> simp_all [act,mirror]

theorem act_reverse (p : Term) : act p b = mirror p := by
  induction p <;> simp_all [act,mirror]

theorem act_neutral (p : Term) : act p c ≃ₛ c := by
  induction p with
  | join _ _ hu hv => exact (Eqv.pair hu hv).trans cc
  | _ => exact .refl _

theorem interchange (p x : Term) : act p x ≃ₛ act x p := by
  induction x with
  | a => rw [act_mark]; exact .refl _
  | b => rw [act_reverse]; exact .refl _
  | c => exact act_neutral p
  | join u v hu hv => exact (join_data _ _ _).trans (.pair hu hv)

/-- A function on spellings representing an addition-preserving map of classes. -/
def AddMap (f : Term → Term) : Prop :=
  (∀ x y, x ≃ₛ y → f x ≃ₛ f y) ∧ ∀ x y, f (x ◇ y) ≃ₛ f x ◇ f y

theorem lawful (p : Term) : AddMap (act p) :=
  ⟨fun _ _ h => change_data p h, join_data p⟩

theorem must_fix {f : Term → Term} (h : AddMap f) : f c ≃ₛ c := by
  have e : f a ◇ f c ≃ₛ f a := (h.2 a c).symm.trans (h.1 _ _ Eqv.splitA.symm)
  exact cancel ((Eqv.swap _ _).trans (e.trans (first_neutral _).symm))

theorem must_reverse {f : Term → Term} (h : AddMap f) (x : Term) :
    f (mirror x) ≃ₛ mirror (f x) :=
  inverse_unique ((h.2 _ _).symm.trans ((h.1 _ _ (opposite x)).trans (must_fix h)))

theorem from_mark {f : Term → Term} (h : AddMap f) (x : Term) :
    f x ≃ₛ act x (f a) := by
  induction x with
  | a => exact .refl _
  | b => exact must_reverse h a
  | c => exact must_fix h
  | join u v hu hv => exact (h.2 _ _).trans (.pair hu hv)

theorem represent {f : Term → Term} (h : AddMap f) (x : Term) :
    f x ≃ₛ act (f a) x := (from_mark h x).trans (interchange _ _)

theorem code_iff (p q : Term) : (∀ x, act p x ≃ₛ act q x) ↔ p ≃ₛ q := by
  constructor
  · intro h; simpa only [act_mark] using h a
  · exact fun h => change_code h

theorem nesting_action (p q x : Term) : act (act p q) x ≃ₛ act p (act q x) := by
  induction p with
  | a => exact .refl _
  | b =>
    exact (interchange _ _).trans ((must_reverse (lawful _) q).trans
      (mirror_congr (interchange x q)))
  | c => exact .refl _
  | join _ _ hu hv => exact .pair hu hv

theorem join_code (p q x : Term) : act (p ◇ q) x = act p x ◇ act q x := rfl

theorem acted_mirror (p x : Term) : act (mirror p) x ≃ₛ mirror (act p x) :=
  (interchange _ _).trans ((must_reverse (lawful _) p).trans (mirror_congr (interchange x p)))

theorem two_flips (p x : Term) : act (mirror p) (mirror x) ≃ₛ act p x := by
  have h := (acted_mirror p (mirror x)).trans (mirror_congr (must_reverse (lawful p) x))
  rwa [reverse_twice] at h

end Splitting
