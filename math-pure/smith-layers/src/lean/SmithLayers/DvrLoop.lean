module

public import SmithLayers.DvrReads

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework IsLocalRing SmithLayers.Measure
open scoped Pointwise
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  {π : R} (u : Irreducible π)

structure Presentation (J : Type) where
  vars : Type
  [fin : Fintype vars]
  inputs : Submodule ℚ (vars → ℚ)
  out : Matrix J vars ℤ
attribute [instance] Presentation.fin

namespace Presentation

variable (p : Nat.Primes) [DecidableEq J] (X Y : Presentation J)

def joint (X Y : Presentation J) : Presentation J :=
  ⟨X.vars ⊕ Y.vars,box X.inputs Y.inputs,Matrix.fromCols X.out Y.out⟩

def divide (p : Nat.Primes) (X : Presentation J) : Presentation J :=
  ⟨X.vars ⊕ J,solve X.inputs ⊤ X.out (mulId J (p.val : ℤ)),snd _ _⟩

def image := inputImage R X.out X.inputs
def rank := read R X.out X.inputs

omit [IsDiscreteValuationRing R] [DecidableEq J] [Fintype J] in
theorem total : (joint X Y).image R = X.image R ⊔ Y.image R :=
  plus_image R X.out Y.out X.inputs Y.inputs

omit [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] in
theorem disk : linear R (mulId J (p.val : ℤ)) = DistribSMul.toLinearMap R (J → R) (p.val : R) := by
  apply LinearMap.ext
  intro x
  rw [mv,cast_scalar_identity,mulId,Matrix.smul_mulVec, Matrix.one_mulVec,Int.cast_natCast]
  rfl

omit [IsDiscreteValuationRing R] in
theorem lifted : (divide p X).image R = lift (p.val : R) (X.image R) := by
  unfold image divide inputImage
  dsimp
  rw [projected,sp_top,top_inf_eq,disk]
  rfl

def observer (a : Irreducible (p.val : R)) : Meter.Observer (meter a J) (Presentation J) where
  image := image R
  block := joint
  advance := divide p
  rankCall := rank R
  sum_image := total R
  divide := lifted R p
  read X := congrArg (fun z : Submodule (ResidueField R) (J → ResidueField R) =>
    Module.finrank (ResidueField R) z) (red_image R X.out X.inputs)

variable (a : Irreducible (p.val : R))

theorem execute (n : ℕ) :
    rel (X.image R) (Y.image R ⊔ level (p.val : R) n) =
      ↑(Meter.run (observer (J:=J) R p a) X Y n) := by
  rw [Meter.program_exact]
  exact finite_record a _ _ _

theorem execute_limit : rel (X.image R) (Y.image R) =
    ⨆ n, ↑(Meter.run (observer (J:=J) R p a) X Y n) :=
  Meter.program_index (observer R p a) rel (exact_limit a) X Y

end Presentation

end SmithLayers.Local
