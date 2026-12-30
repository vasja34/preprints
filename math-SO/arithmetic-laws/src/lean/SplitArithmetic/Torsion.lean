import SplitArithmetic.Shears
import SplitArithmetic.Arity
import Mathlib.LinearAlgebra.Matrix.Rank
open scoped nonZeroDivisors

/-! Rational passage removes exactly the torsion. The rational model
is the actual cokernel, not a supplementary space of the right size. -/
namespace SplitArithmetic.Flag
open Matrix Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W]
    {G : Type} [AddCommGroup G] {P : ArrayZ ι} {q : Space ι →ₗ[ℚ] W} {g : Col ι →ₗ[ℤ] G}

theorem canonical (P : ArrayZ ι) :
    QuotientData (rationalB P) (rationalB P).range.mkQ :=
  ⟨Submodule.mkQ_surjective _,Submodule.ker_mkQ _⟩

omit [DecidableEq ι] in
theorem integral (P : ArrayZ ι) : Build.Presents P (project P) :=
  ⟨Submodule.mkQ_surjective _,Submodule.ker_mkQ _⟩

omit [DecidableEq ι] in
theorem clear (x : Space ι) : ∃ k : ℤ⁰, ∃ y, includeZ ι y = k • x := by
  obtain ⟨d,u,a,h⟩ := clear_vector x
  refine ⟨⟨d,mem_nonZeroDivisors_iff_ne_zero.mpr (by omega)⟩,a,?_⟩
  rw [Submonoid.mk_smul,← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  exact funext h

theorem column_relation (P : ArrayZ ι) (x : Col ι) :
    includeZ ι (relations P x) = rationalB P (includeZ ι x) := by
  rw [relations_at,boundary,map_sub,integer_column,rationalB,LinearMap.sub_apply]
  rfl

theorem kernel_torsion (c : QuotientData (rationalB P) q) (e : Build.Presents P g)
    {x : Col ι} : view q x = 0 ↔ ∃ k : ℤ⁰, k • g x = 0 := by
  change q (includeZ ι x) = 0 ↔ _
  rw [← LinearMap.mem_ker,c.exactness]
  constructor
  · rintro ⟨y,u⟩
    obtain ⟨k,z,b⟩ := clear y
    refine ⟨k,?_⟩
    have t : relations P z = k • x := by
      have l : includeZ ι (relations P z) = includeZ ι (k • x) := by
        rw [column_relation,b,Submonoid.smul_def,Submonoid.smul_def,map_zsmul,map_zsmul,u]
      exact funext fun i => Int.cast_injective (α:=ℚ) (congrFun l i)
    rw [Submonoid.smul_def,← map_zsmul,← LinearMap.mem_ker,e.2]
    exact ⟨z,t⟩
  rintro ⟨k,t⟩
  rw [Submonoid.smul_def,← map_zsmul,← LinearMap.mem_ker,e.2] at t
  obtain ⟨z,p⟩ := t
  have a := column_relation P z
  rw [p,map_zsmul] at a
  have h := (rationalB P).range.smul_mem ((k.val:ℚ)⁻¹)
    (show k.val • includeZ ι x ∈ (rationalB P).range from ⟨_,a.symm⟩)
  rwa [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ (by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp k.property)] at h

theorem localized (c : QuotientData (rationalB P) q) (e : Build.Presents P g) :
    ∃ f : G →ₗ[ℤ] W, (∀ x, f (g x) = view q x) ∧ IsLocalizedModule ℤ⁰ f := by
  have k : g.ker ≤ (view q).toIntLinearMap.ker := fun x t =>
    (kernel_torsion c e).mpr ⟨1,by rw [LinearMap.mem_ker.mp t,smul_zero]⟩
  obtain ⟨f,a⟩ := Build.descend e.1 _ k
  change ∀ x, f (g x) = view q x at a
  refine ⟨f,a,⟨?_,?_,?_⟩⟩
  · intro m
    rw [Module.End.isUnit_iff]
    have z : (m.val:ℚ) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp m.property
    change Function.Bijective (fun x : W => m.val • x)
    simp_rw [← Int.cast_smul_eq_zsmul ℚ]
    exact (isUnit_iff_ne_zero.mpr z).smul_bijective
  · intro y
    obtain ⟨x,rfl⟩ := c.onto y
    obtain ⟨m,z,h⟩ := clear x
    refine ⟨(g z,m),?_⟩
    change m • q x = f (g z)
    rw [a]
    change m • q x = q (includeZ ι z)
    rw [h,Submonoid.smul_def,Submonoid.smul_def,map_zsmul]
  intro x y l
  obtain ⟨z,h⟩ := e.1 (x-y)
  have b : view q z = 0 := by rw [← a,h,map_sub,l,sub_self]
  obtain ⟨m,v⟩ := (kernel_torsion c e).mp b
  exact ⟨m,by rwa [h,smul_sub,sub_eq_zero] at v⟩

theorem same_rank (c : QuotientData (rationalB P) q) (e : Build.Presents P g) :
    finrank ℚ W = finrank ℤ G := by
  obtain ⟨f,_,t⟩ := localized c e
  rw [IsFractionRing.finrank_right_eq ℤ ℚ W]
  exact IsLocalizedModule.finrank_eq ℤ⁰ f le_rfl

end SplitArithmetic.Flag
