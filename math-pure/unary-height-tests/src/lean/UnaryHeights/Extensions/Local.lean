module

public import UnaryHeights.Extensions.Action

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
abbrev Weights := Nat.Primes → ℝ≥0
structure Atlas (A : ArithmeticGaussianGeometry) where
  N : Nat.Primes → CompleteMeasuredSubmoduleSystem.{0} ℤ
  f : ∀ p, Frame (place A p) (N p)

def foreignPart (A : ArithmeticGaussianGeometry) (w : Weights) : Atlas A :=
  ⟨fun p => (realize A p (w p)).N,fun p => (realize A p (w p)).f⟩

namespace Modify
variable (A : ArithmeticGaussianGeometry) (w : Atlas A) (p : Nat.Primes) {i k : Type} [Fintype i] [Fintype k]
abbrev F := w.f p
abbrev T := (F A w p).model

theorem cl (S : A.M.Sub i) : A.realize p S ∈ (place A p).C i := (A.isPure_and_localRank_eq_rank p S).1.1

def sp : A.M.Sub i →o (T A w p).Sub i where
  toFun S := (F A w p).j (A.realize p S)
  monotone' X Y h := ((F A w p).ord (cl A p X) (cl A p Y)).mpr ((A.realize p).monotone h)

theorem pure (S : A.M.Sub i) :
    (T A w p).IsPure (sp A w p S) ∧ (T A w p).localRank (sp A w p S) = FiniteMassSubmoduleSystem.rank S :=
  ⟨(F A w p).pure (A.isPure_and_localRank_eq_rank p S).1, ((F A w p).rank (cl A p S)).trans (A.isPure_and_localRank_eq_rank p S).2⟩

def chart : GeometryPlace (A.M.Sub Unit) :=
  GeometryPlace.placeOfRealization (T A w p) A.mass (sp A w p) (fun S => (pure A w p S).1) (fun S => (pure A w p S).2)

theorem matrix (t : Matrix k i ℤ) (S : A.M.Sub i) :
    (sp A w p S).map t ≤ sp A w p (S.map (intMatrixCast ℚ t)) ∧
    (T A w p).rel (sp A w p (S.map (intMatrixCast ℚ t))) ((sp A w p S).map t) =
    (place A p).rel (A.realize p (S.map (intMatrixCast ℚ t))) ((A.realize p S).map t) := by
  let f := F A w p
  let X := A.realize p S
  let Y := A.realize p (S.map (intMatrixCast ℚ t))
  have m := (place A p).map_mem_C t X (cl A p S)
  have n := cl A p (S.map (intMatrixCast ℚ t))
  change (f.j X).map t ≤ f.j Y ∧ (w.N p).rel (f.j Y) ((f.j X).map t) = _
  rw [← f.image t (cl A p S)]
  exact ⟨(f.ord m n).mpr (A.map_realize_le p t S),f.rel n m⟩

theorem price (X Y : A.M.Sub i) (v : i → ℤ) :
    (T A w p).rel (sp A w p X) (sp A w p Y ⊔ Sub.columnImage v (T A w p).o) =
    (place A p).rel (A.realize p X) (A.realize p Y ⊔ Sub.columnImage v (place A p).o) := by
  let f := F A w p
  let t : Matrix i Unit ℤ := Matrix.of fun j _ => v j
  have o : (place A p).o ∈ (place A p).C Unit := ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem
  have z := (place A p).map_mem_C t _ o
  change (w.N p).rel (f.j (A.realize p X))
    (f.j (A.realize p Y) ⊔ (f.j (place A p).o).map t) = _
  rw [← f.image t o,← f.add (cl A p Y) z]
  exact f.rel (cl A p X) (((place A p).C i).sup_mem (cl A p Y) z)

end Modify
end LocalExtensions
