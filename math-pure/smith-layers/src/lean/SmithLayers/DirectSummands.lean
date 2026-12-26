module

public import SmithLayers.Primitive
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective

@[expose] public section

noncomputable section
namespace SmithLayers.Duality

open SmithLayers.Integral Module
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
abbrev Lattice (M : Type) [AddCommGroup M] := Submodule ℤ M
abbrev hull (U : Lattice M) := AddSubgroup.toIntSubmodule (saturation U.toAddSubgroup)
abbrev Pure (U : Lattice M) : Prop := Tensor.Primitive U.toAddSubgroup

theorem hull_iff (U : Lattice M) (x : M) :
    x ∈ hull U ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ U := sat_iff U.toAddSubgroup x

theorem hull_le (U : Lattice M) : U ≤ hull U := inside_sat U.toAddSubgroup

theorem pure_hull (U : Lattice M) : Pure (hull U) := by
  intro x h
  obtain ⟨a,r,g⟩ := (hull_iff (hull U) x).mp h
  obtain ⟨b,s,l⟩ := (hull_iff U _).mp g
  exact (hull_iff U x).mpr ⟨b*a,mul_ne_zero s r,by rw [mul_smul];exact l⟩

theorem pure_inf {U V : Lattice M} (p : Pure U) (q : Pure V) : Pure (U ⊓ V) := by
  intro x h
  obtain ⟨a,r,g⟩ := (hull_iff (U ⊓ V) x).mp h
  exact ⟨p ((hull_iff U x).mpr ⟨a,r,g.1⟩),q ((hull_iff V x).mpr ⟨a,r,g.2⟩)⟩

theorem pure_quotient {U : Lattice M} (p : Pure U) : IsTorsionFree ℤ (M ⧸ U) := by
  refine isTorsionFree_iff_smul_eq_zero.mpr fun n q h => or_iff_not_imp_left.mpr fun a => ?_
  obtain ⟨x,rfl⟩ := U.mkQ_surjective q
  rw [← map_smul] at h
  exact (Submodule.Quotient.mk_eq_zero U).mpr
    (p ((hull_iff U x).mpr ⟨n,a,(Submodule.Quotient.mk_eq_zero U).mp h⟩))

variable [Module.Finite ℤ M]

theorem retract {U : Lattice M} (p : Pure U) :
    ∃ r : M →ₗ[ℤ] U, ∀ x : U, r x.val = x := by
  let := pure_quotient p
  obtain ⟨j,h⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  refine ⟨(LinearMap.id - j.comp U.mkQ).codRestrict U ?_,?_⟩
  swap
  · intro x
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (x-j (U.mkQ x)) = 0
    rw [map_sub,←LinearMap.comp_apply,h,LinearMap.id_apply,sub_self]
  intro x
  apply Subtype.ext
  change x.val-j (U.mkQ x.val) = x.val
  rw [show U.mkQ x.val = 0 from (Submodule.Quotient.mk_eq_zero U).mpr x.property,map_zero,sub_zero]

theorem extend {U : Lattice M} (p : Pure U) (f : U →ₗ[ℤ] N) :
    ∃ g : M →ₗ[ℤ] N, ∀ x : U, g x.val = f x := by
  obtain ⟨r,h⟩ := retract p
  exact ⟨f.comp r,fun x => by rw [LinearMap.comp_apply,h]⟩

theorem hull_test (U : Lattice M) (x : M) :
    x ∈ hull U ↔ ∀ f ∈ U.dualAnnihilator, f x = 0 := by
  constructor
  · intro s f h
    obtain ⟨n,g,e⟩ := (hull_iff _ _).mp s
    have t := (Submodule.mem_dualAnnihilator f).mp h _ e
    rw [map_smul,smul_eq_mul] at t
    exact (mul_eq_zero.mp t).resolve_left g
  intro h
  let V := hull U
  let := pure_quotient (pure_hull U)
  have v : V.mkQ x = 0 := by
    apply (evalEquiv ℤ (M ⧸ V)).injective
    rw [map_zero]
    ext f
    change f (V.mkQ x) = 0
    apply h (f.comp V.mkQ)
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro m e
    rw [LinearMap.comp_apply, show V.mkQ m = 0 from
      (Submodule.Quotient.mk_eq_zero V).mpr (hull_le U e),map_zero]
  exact (Submodule.Quotient.mk_eq_zero V).mp v

omit [Module.Finite ℤ M] in
theorem pure_ann (U : Lattice M) : Pure U.dualAnnihilator := by
  intro f h
  obtain ⟨n,g,e⟩ := (hull_iff U.dualAnnihilator f).mp h
  refine (Submodule.mem_dualAnnihilator _).mpr fun x m => ?_
  exact (mul_eq_zero.mp ((Submodule.mem_dualAnnihilator _).mp e x m)).resolve_left g

theorem polar {U : Lattice M} (u : Pure U) (x : M) :
    x ∈ U ↔ ∀ f ∈ U.dualAnnihilator, f x = 0 :=
  ⟨fun h => (hull_test U x).mp (hull_le U h), fun h => u ((hull_test U x).mpr h)⟩

end SmithLayers.Duality
