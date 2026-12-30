import Splitting.Products

namespace Splitting.Panels
open Splitting Splitting.Term

/-- AddMap contains well-definedness on structural classes and preservation
    of join. Both injectivity and surjectivity here are properties of classes. -/
def JoinBijection (f : Term → Term) : Prop :=
  AddMap f ∧
  (∀ x y, f x ≃ₛ f y → x ≃ₛ y) ∧
  (∀ y, ∃ x, f x ≃ₛ y)

def CarriesProduct (f : Term → Term) (d e : Term) : Prop :=
  ∀ x y, f (law d x y) ≃ₛ law e (f x) (f y)

def ArithmeticIso (d e : Term) : Prop :=
  ∃ f, JoinBijection f ∧ CarriesProduct f d e

variable {f : Term → Term} {d e x y u v : Term}

/-- Surjectivity at the single class A already forces a join map to be the
    identity or the common reversal on every class. -/
theorem join_directions (hf : AddMap f) (hit : ∃ x, f x ≃ₛ a) :
    (∀ x, f x ≃ₛ x) ∨ (∀ x, f x ≃ₛ mirror x) := by
  obtain ⟨p, hp⟩ := hit
  have reaches : act (f a) p ≃ₛ a := (represent hf p).symm.trans hp
  rcases (build_mark _ _).mp reaches with ⟨positive, _⟩|⟨negative, _⟩
  · exact .inl (fun x => (represent hf x).trans (change_code positive x))
  · exact .inr (fun x => (represent hf x).trans (change_code negative x))

theorem product_congr (e : Term) (hx : x ≃ₛ u) (hy : y ≃ₛ v) :
    law e x y ≃ₛ law e u v :=
  ((bilinear e).2 y).1 _ _ hx |>.trans (((bilinear e).1 u).1 _ _ hy)

theorem iso_necessary (iso : ArithmeticIso d e) : e ≃ₛ d ∨ e ≃ₛ mirror d := by
  obtain ⟨f, bij, keep⟩ := iso
  have atMark := keep a a
  rw [observe_mark] at atMark
  rcases join_directions bij.1 (bij.2.2 a) with pos|neg
  · have k := atMark.trans (product_congr e (pos a) (pos a))
    rw [observe_mark] at k
    exact .inl (k.symm.trans (pos d))
  · have k := atMark.trans ((product_congr e (neg a) (neg a)).trans
      (reflected_inputs (bilinear e) a a))
    rw [observe_mark] at k
    exact .inr (k.symm.trans (neg d))

theorem identity_bijection : JoinBijection (fun x => x) :=
  ⟨lawful a, fun _ _ h => h, fun y => ⟨y, .refl _⟩⟩

theorem mirror_bijection : JoinBijection mirror := by
  refine ⟨lawful b, ?_, ?_⟩
  · intro x y h
    have k := mirror_congr h
    rw [reverse_twice, reverse_twice] at k
    exact k
  · intro y
    exact ⟨mirror y, by rw [reverse_twice]; exact .refl _⟩

theorem mirror_carries (h : e ≃ₛ mirror d) : CarriesProduct mirror d e := by
  intro x y
  have eq := reflect_law d (mirror x) (mirror y)
  rw [reverse_twice, reverse_twice] at eq
  exact eq.trans (change_code h.symm _)

theorem arithmetic_iso_iff (d e : Term) :
    ArithmeticIso d e ↔ e ≃ₛ d ∨ e ≃ₛ mirror d := by
  refine ⟨iso_necessary, ?_⟩
  rintro (h|h)
  · exact ⟨_, identity_bijection, fun _ _ => change_code h.symm _⟩
  · exact ⟨_, mirror_bijection, mirror_carries h⟩

end Splitting.Panels
