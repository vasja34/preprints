module

public import UnaryHeights.Comparison.Descent

@[expose] public section

noncomputable section
namespace RankComparison.Cycle
open Function
variable {X Y Z : Type} {f : X → X} {x : X} {g : Y → Y} {y : Y} {k : Z → Z} {z : Z}
variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (ZMod p) L] [CharP L p]

abbrev Arrow (f : X → X) (x : X) (g : Y → Y) (y : Y) :=
  {h : Orbit f x → Orbit g y // ∀ a, h (next f x a) = next g y (h a)}

def pull (h : Arrow f x g y) : R g y p L →ₐ[ZMod p] R f x p L :=
  (AlgHom.pi (fun a => eval g y p L (h.val a))).codRestrict (functions f x p L) (by
    intro u a
    change eval g y p L (h.val (next f x a)) u = (eval g y p L (h.val a) u)^p
    rw [h.property,eval_step])

theorem natural (h : Arrow f x g y) (u : R g y p L) (a : Orbit f x) :
    eval f x p L a (pull p L h u) = eval g y p L (h.val a) u := rfl

theorem id : pull p L (⟨fun a => a,fun _ => rfl⟩ : Arrow f x f x) = AlgHom.id _ _ := rfl

theorem comp (h : Arrow f x g y) (r : Arrow g y k z) :
    pull p L (⟨r.val ∘ h.val,fun a => (congrArg r.val (h.property a)).trans (r.property _)⟩ :
      Arrow f x k z) = (pull p L h).comp (pull p L r) := rfl

variable [IsAlgClosed L]

-- Geometric points recover even the morphism, over the base field.
theorem full (d : 0 < period g y) : Bijective (pull (f := f) (x := x) (g := g) (y := y) p L) := by
  constructor
  · intro h k t
    apply Subtype.ext
    funext a
    apply (points g y p L d).1
    ext u
    rw [← natural,← natural,t]
  · intro m
    choose h hh using fun a : Orbit f x => (points g y p L d).2 ((eval f x p L a).comp m)
    have e (a : Orbit f x) (u : R g y p L) :
        eval g y p L (h a) u = eval f x p L a (m u) := DFunLike.congr_fun (hh a) u
    have move (a) : h (next f x a) = next g y (h a) := by
      apply (points g y p L d).1
      ext u
      rw [e,eval_step,eval_step,e]
    refine ⟨⟨h,move⟩,?_⟩
    ext u a
    exact e a u

end RankComparison.Cycle
