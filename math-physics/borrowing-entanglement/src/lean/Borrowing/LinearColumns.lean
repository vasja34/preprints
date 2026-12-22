module

public import Borrowing.Modular
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! The increment condition holds for actual column maps between vector spaces. -/
noncomputable section
namespace Borrowing
open Module LinearMap
variable (K M : Type*) [DivisionRing K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

def linearDimension : Dimension (Submodule K M) where
  size A := (finrank K A : ℝ)
  mono _ _ h := Nat.cast_le.mpr (Submodule.finrank_mono h)
  modular A B := by exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

variable {K M} {N : Type*} [AddCommGroup N] [Module K N]

theorem image_nullity (f : M →ₗ[K] N) (A : Submodule K M) :
    finrank K (A.map f) + finrank K (A ⊓ ker f : Submodule K M) = finrank K A := by
  have h := finrank_range_add_finrank_ker (f.domRestrict A)
  rw [range_domRestrict,ker_domRestrict,← Submodule.finrank_map_subtype_eq A,
    Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

theorem linear_columns [FiniteDimensional K N] {σ : Type*} (f : σ → M →ₗ[K] N) :
    ColumnMaps (linearDimension K M) (linearDimension K N) (fun i A => A.map (f i)) := by
  refine ⟨fun i _ _ h => Submodule.map_mono h,?_⟩
  intro i A B h
  simp only [linearDimension]
  have hn : ∀ D : Submodule K M, (finrank K (D.map (f i)) : ℝ) +
      finrank K (D ⊓ ker (f i) : Submodule K M) = finrank K D := by
    intro D
    exact_mod_cast image_nullity (f i) D
  have he := Submodule.finrank_mono (inf_le_inf_right (ker (f i)) h)
  have he' : (finrank K (A ⊓ ker (f i) : Submodule K M) : ℝ) ≤
      finrank K (B ⊓ ker (f i) : Submodule K M) := Nat.cast_le.mpr he
  linarith only [hn A,hn B,he']

end Borrowing
