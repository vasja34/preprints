import SplitArithmetic.Lift
import Mathlib.LinearAlgebra.Determinant

/-! Negative squares in finite rational vector spaces. Evenness follows
from the sign of a determinant, including for any invariant subspace. -/
namespace SplitArithmetic.Flag
open Module
variable {W : Type} [AddCommGroup W] [Module ℚ W] {d : ℚ}

def squaresOn (d : ℚ) (T : End ℚ W) (A : Submodule ℚ W) :=
  ∀ x ∈ A, T (T x) = (-d) • x

def negative (d : ℚ) (T : End ℚ W) :=
  ∀ x, T (T x) = (-d) • x

theorem even_space {F : End ℚ W} (p : 0 < d) (v : negative d F) :
    Even (finrank ℚ W) := by
  have e : F*F = (-d) • (1 : End ℚ W) := LinearMap.ext v
  have k := congrArg LinearMap.det e
  rw [map_mul,LinearMap.det_smul,map_one,mul_one] at k
  by_contra g
  exact ((Nat.not_even_iff_odd.mp g).pow_neg (neg_neg_of_pos p)).not_ge (k ▸ mul_self_nonneg _)

theorem even_part {F : End ℚ W} (A : Submodule ℚ W)
    (u : ∀ x ∈ A, F x ∈ A) (p : 0 < d) (e : negative d F) : Even (finrank ℚ A) :=
  even_space (F := (F ∘ₗ A.subtype).codRestrict A (fun x => u x.val x.property)) p
    (fun x => Subtype.ext (e x.val))

theorem two_copies [FiniteDimensional ℚ W] (e : Even (finrank ℚ W)) (d : ℚ) : ∃ F : End ℚ W, negative d F := by
  obtain ⟨n,v⟩ := e
  let U := Fin n → ℚ
  have k : finrank ℚ W = finrank ℚ (U × U) := by
    rw [finrank_prod,show finrank ℚ U = n by simp [U],v]
  let j := LinearEquiv.ofFinrankEq (R:=ℚ) W (U × U) k
  let t : End ℚ (U × U) :=
    ((-d) • (LinearMap.snd ℚ U U)).prod (LinearMap.fst ℚ U U)
  refine ⟨j.symm.toLinearMap ∘ₗ t ∘ₗ j.toLinearMap,fun x => ?_⟩
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,j.apply_symm_apply]
  apply j.injective
  rw [j.apply_symm_apply,map_smul]
  rfl

theorem complement {A C : Submodule ℚ W} (u : A ≤ C) :
    ∃ K : Submodule ℚ W, A ⊔ K = C ∧ Disjoint A K := by
  obtain ⟨H,h⟩ := A.exists_isCompl
  refine ⟨H ⊓ C,?_,h.disjoint.mono_right inf_le_left⟩
  exact (sup_inf_assoc_of_le _ u).symm.trans (by rw [h.sup_eq_top,inf_of_le_right le_top])

end SplitArithmetic.Flag
