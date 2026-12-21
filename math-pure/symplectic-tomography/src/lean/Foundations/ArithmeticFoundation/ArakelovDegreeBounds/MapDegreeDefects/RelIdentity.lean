-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι : Type} [Fintype ι] {A B a b : M.toSubmoduleSystem.Sub ι}

theorem rel_identity_map_degree_defects (h : a ≤ A) (B : M.toSubmoduleSystem.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have h₁ : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [inf_comm, ← sup_inf_assoc_of_le B h, inf_comm, M.rel_inf, ← M.rel_identity, ← sup_assoc, sup_eq_left.2 h]
  have h₂ : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.rel_sup_left]
    exact M.rel_identity_anti (by rw [← inf_assoc, inf_right_comm _ a B, inf_assoc A B B, inf_idem])
  rw [M.rel_add le_sup_left (sup_le h inf_le_left), h₁, h₂]

theorem rel_identity_unit (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.rel_identity_map_degree_defects h B, M.rel_identity_map_degree_defects h' a, sup_comm B, sup_comm b, inf_comm B, inf_comm b,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B), M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    add_add_add_comm]
end MeasuredSubmoduleSystem

end ArithmeticProofFramework
