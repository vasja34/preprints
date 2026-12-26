module

public import SmithLayers.DvrMeter
public import SmithLayers.Rational
public import SmithLayers.Smith

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework SmithLayers.Integral SmithLayers.Measure
variable {I J B C : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (R : Type) [CommRing R]

def linear (A : Matrix J I ℤ) := (intMatrixCast R A).mulVecLin
def null (A : Matrix J I ℤ) := LinearMap.ker (linear R A)
def span (A : Matrix J I ℤ) := LinearMap.range (linear R A)

omit [Fintype J] in
theorem mv (A : Matrix J I ℤ) (x : I → R) :
    linear R A x = (intMatrixCast R A).mulVec x := rfl

omit [Fintype J] in
theorem product (A : Matrix J I ℤ) (U : Matrix I B ℤ) :
    linear R (A * U) = (linear R A).comp (linear R U) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,mv,mv,mv,cast_product,Matrix.mulVec_mulVec]

omit [Fintype J] in
theorem equations (S : Submodule ℚ (I → ℚ)) : ∃ A : Matrix I I ℤ, null ℚ A = S := by
  classical
  obtain ⟨T,h⟩ := S.exists_isCompl
  let p := T.projection S h.symm
  let f := LinearMap.toMatrix' p
  obtain ⟨n,a,z,c⟩ := Integral.clear (fun x : I × I => f x.1 x.2)
  let A := Matrix.of fun i j => z (i,j)
  have b : intMatrixCast ℚ A = (n:ℚ) • f := by
    ext i j
    exact congrFun c (i,j)
  have t : linear ℚ A = (n:ℚ) • p := by
    apply LinearMap.ext
    intro x
    rw [mv,b,Matrix.smul_mulVec,LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨A,?_⟩
  rw [null,t,LinearMap.ker_smul _ _ (Nat.cast_ne_zero.mpr a),Submodule.ker_projection]

def equation (S : Submodule ℚ (I → ℚ)) := (equations S).choose
def sp (R : Type) [CommRing R] (S : Submodule ℚ (I → ℚ)) := null R (equation S)

theorem on_rational (S : Submodule ℚ (I → ℚ)) : null ℚ (equation S) = S :=
  (equations S).choose_spec

omit [Fintype J] in
theorem transport_zero (U : Matrix I B ℤ) (A : Matrix J I ℤ)
    (e : span ℚ U ≤ null ℚ A) : span R U ≤ null R A := by
  have z : A * U = 0 := by
    have c : intMatrixCast ℚ (A * U) = 0 := by
      apply Matrix.mulVec_injective
      funext x
      rw [← mv,product,LinearMap.comp_apply,Matrix.zero_mulVec]
      exact e (LinearMap.mem_range_self _ _)
    exact Matrix.ext (fun i j => Int.cast_injective (α:=ℚ)
      (show ((A * U) i j : ℚ) = ((0:ℤ):ℚ) from (congrFun (congrFun c i) j).trans
        (Int.cast_zero.symm)))
  rintro _ ⟨x,rfl⟩
  change linear R A (linear R U x) = 0
  rw [← LinearMap.comp_apply, ← product,z,mv,cast_nil,Matrix.zero_mulVec]

theorem unit_inj [DecidableEq I] {U : Matrix J I ℤ} (s : Retracts U) :
    Function.Injective (linear R U) := by
  obtain ⟨L,e⟩ := s.cast R
  exact Function.LeftInverse.injective (f := linear R U) (g := L.mulVec) fun x => by
    rw [mv,Matrix.mulVec_mulVec,e,Matrix.one_mulVec]

theorem unit_rank [DecidableEq I] {U : Matrix J I ℤ} (s : Retracts U) [Nontrivial R] :
    Module.finrank R (span R U) = Fintype.card I := by
  rw [span, ← (LinearEquiv.ofInjective _ (unit_inj R s)).finrank_eq,Module.finrank_pi]

end SmithLayers.Local
