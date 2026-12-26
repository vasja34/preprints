module

public import SmithLayers.Boxes

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework IsLocalRing SmithLayers.Measure
open scoped Pointwise
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  {π : R} (u : Irreducible π)

def inputImage (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ)) :=
  (sp R S).map (linear R A)
def residueImage (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ)) :=
  (red (sp R S)).map (linear (ResidueField R) A)
def read (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ)) :=
  Module.finrank (ResidueField R) (residueImage R A S)

omit [Fintype J] [CharZero R] in
theorem red_image (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ)) :
    residueImage R A S = red (inputImage R A S) := by
  rw [residueImage,inputImage,red,red,← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  exact natural R (residue R) A

omit [IsDiscreteValuationRing R] in
theorem included (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ))
    (W : Submodule ℚ (J → ℚ)) (a : S.map (linear ℚ A) ≤ W) :
    inputImage R A S ≤ sp R W :=
  (image_inclusion R S A).trans (monotone R a)

theorem residue_inclusion (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ))
    (W : Submodule ℚ (J → ℚ)) (a : S.map (linear ℚ A) ≤ W) :
    residueImage R A S ≤ red (sp R W) := by
  rw [red_image]
  exact Submodule.map_mono (included R A S W a)

include u

theorem reduction_rank (S : Submodule ℚ (I → ℚ)) :
    Module.finrank (ResidueField R) (red (sp R S)) = Module.finrank ℚ S := by
  apply Nat.cast_injective (R:=ℕ∞)
  rw [← layer u,← meet,sp_pure R S u.ne_zero,intrinsic u,one_mul,sp_rank]

omit [CharZero R] in
theorem first (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ)) :
    rel (inputImage R A S) (level π 1) = read R A S := by rw [read,red_image,layer u]

theorem through (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ))
    (W : Submodule ℚ (J → ℚ)) (a : S.map (linear ℚ A) ≤ W) :
    rel (inputImage R A S) (π • sp R W) = read R A S := by
  have b := sp_pure R W u.ne_zero 1
  rw [pow_one] at b
  rw [← b,← meet,← inf_assoc,inf_eq_left.mpr (included R A S W a),meet,first R u]

theorem bounds (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ))
    (W : Submodule ℚ (J → ℚ)) (a : S.map (linear ℚ A) ≤ W) :
    let X := inputImage R A S
    let Y := sp R W
    rel Y (X ⊔ π • Y) =
      ↑(Module.finrank (ResidueField R) (red Y) - read R A S) ∧
    rel X (π • Y) = ↑(read R A S) := by
  refine ⟨?_, through R u A S W a⟩
  have t := intrinsic u (sp R W) 1
  rw [pow_one,one_mul,sp_rank R,← reduction_rank R u] at t
  have b : π • sp R W ≤ sp R W := by
    rw [← pow_one π, ← sp_pure R W u.ne_zero]
    exact inf_le_left
  rw [chain (le_sup_right : π • sp R W ≤ inputImage R A S ⊔ _)
    (sup_le (included R A S W a) b),join,through R u A S W a] at t
  have c : read R A S ≤ Module.finrank (ResidueField R) (red (sp R W)) :=
    Submodule.finrank_mono (residue_inclusion R A S W a)
  apply le_antisymm
  · apply (ENat.add_le_add_iff_right (show (read R A S : ℕ∞) ≠ ⊤ from WithTop.coe_ne_top)).mp
    rw [t,← Nat.cast_add,Nat.sub_add_cancel c]
  apply (ENat.add_le_add_iff_right (show (read R A S : ℕ∞) ≠ ⊤ from WithTop.coe_ne_top)).mp
  rw [t,← Nat.cast_add,Nat.sub_add_cancel c]

theorem comparison (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ)) :
    ((Module.finrank ℚ (S.map (linear ℚ A)) - read R A S : ℕ) : ℕ∞) ≤
      rel (sp R (S.map (linear ℚ A))) (inputImage R A S) := by
  rw [← reduction_rank R u,← (bounds R u A S _ le_rfl).1]
  exact anti _ le_sup_left

omit [CharZero R] in
theorem ramified_two :
    rel (⊤ : Submodule R (Unit → R)) (π^2 • (⊤ : Submodule R (Unit → R))) = 2 ∧
    Module.finrank (ResidueField R) (red (⊤ : Submodule R (Unit → R))) = 1 := by
  constructor
  · simpa [level] using margin (I:=Unit) u 2
  rw [full_red,finrank_top,Module.finrank_pi,Fintype.card_unit]


end SmithLayers.Local
