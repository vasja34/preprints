module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace HiddenSigns

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


theorem split_rank (A B : L) (full : A ⊔ B = ⊤) (apart : A ⊓ B = ⊥)
    (base : val (⊥ : L) = 0) :
    val A + val B = val (⊤ : L) := by
  have e := val_sup_add_val_inf A B
  rw [full,apart,base] at e
  linarith

theorem half_rank (A B C : L) (ab : val A + val B = 1) (bc : val B + val C = 1)
    (ca : val C + val A = 1) : val A = 1/2 ∧ val B = 1/2 ∧ val C = 1/2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem no_common_cell (A B C : L) (ab : A ⊓ B = ⊥) (ac : A ⊓ C = ⊥)
    (bc : B ⊔ C = ⊤) (big : A ≠ ⊥) :
    A ⊓ (B ⊔ C) ≠ (A ⊓ B) ⊔ (A ⊓ C) := by
  simpa only [bc,inf_top_eq,ab,ac,sup_idem] using big

theorem cover_cell (A B C : L) (i : A ≤ C) (j : B ≤ C)
    (r : val C = val A + val B - val (A ⊓ B)) : A ⊔ B = C := by
  by_contra h
  have l := strict (lt_of_le_of_ne (sup_le i j) h)
  linarith [val_sup_add_val_inf A B]

theorem shared_colour (u v w : ℕ) (h : u = v) : (u = w) ↔ (v = w) := by rw [h]

end HiddenSigns
