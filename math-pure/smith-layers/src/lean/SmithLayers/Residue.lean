module

public import SmithLayers.Adic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open IsLocalRing
open scoped Pointwise

variable {R M : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] {π : R} (u : Irreducible π)
  {I J : Type} [Fintype I] [Fintype J]

def reduction (R I : Type) [CommRing R] [IsLocalRing R] :
    (I → R) →ₛₗ[residue R] (I → ResidueField R) where
  toFun x := fun i => residue R (x i)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def project (R I : Type) [CommRing R] [IsLocalRing R] :
    (I → R) →ₗ[R] (I → ResidueField R) where
  toFun := reduction R I
  map_add' := map_add _
  map_smul' c x := by
    rw [map_smulₛₗ]
    exact (IsScalarTower.algebraMap_smul (ResidueField R) c (reduction R I x))

def red (X : Submodule R (I → R)) := X.map (reduction R I)

def level (π : R) (n : ℕ) : Submodule R M := π^n • (⊤ : Submodule R M)

omit [Fintype I] in
theorem onto : Function.Surjective (reduction R I) := by
  intro y
  choose x h using fun i => residue_surjective (y i)
  exact ⟨x,funext h⟩

omit [Fintype I] in
theorem full_red : red (⊤ : Submodule R (I → R)) = ⊤ := by
  rw [red,Submodule.map_top,LinearMap.range_eq_top.mpr onto]

include u

theorem levels (n : ℕ) : level π n = (maximalIdeal R)^n • (⊤ : Submodule R M) := by
  rw [u.maximalIdeal_eq,Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul]
  rfl

omit [Fintype I] in
theorem kernel : LinearMap.ker (project R I) = level π 1 := by
  rw [level,pow_one]
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_smul_pointwise_iff_exists]
  change (fun i => residue R (x i)) = (0:I → ResidueField R) ↔ _
  simp only [funext_iff,Pi.zero_apply,residue_eq_zero_iff,u.maximalIdeal_eq,
    Ideal.mem_span_singleton,Pi.smul_apply,smul_eq_mul, Submodule.mem_top,true_and]
  constructor
  · intro h
    choose y a using h
    exact ⟨y,fun i => (a i).symm⟩
  rintro ⟨y,h⟩ i
  exact ⟨y i,(h i).symm⟩

theorem layer (X : Submodule R (I → R)) :
    rel X (level π 1) = Module.finrank (ResidueField R) (red X) := by
  rw [← kernel u,ker_test]
  have s : Function.Surjective (algebraMap R (ResidueField R)) := residue_surjective
  have t := Module.length_eq_of_surjective (M := ↥(red X)) s
  rw [Module.length_eq_finrank] at t
  exact t

theorem unary_step :
    rel (⊤ : Submodule R (I → R)) (level π 1) = Fintype.card I := by
  rw [layer u,full_red,finrank_top,Module.finrank_pi]

end SmithLayers.Local
