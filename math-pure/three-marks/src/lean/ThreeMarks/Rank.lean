module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace ThreeMarks

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


variable {M : Type*} [CompleteRankLattice M]

def lost (f : L → M) (k : ℝ) (A B : L) : ℝ :=
  k * val (A ⊔ B) - val (f A ⊔ f B)

theorem double_join (A B : L) : rankDistance A B =
    2 * val (A ⊔ B) - val A - val B := by
  unfold rankDistance
  linarith [val_sup_add_val_inf A B]

theorem distance_zero (A B : L) (h : rankDistance A B = 0) : A = B := by
  have e : A ⊔ B = A ⊓ B := by
    by_contra ne
    have lo : A ⊓ B ≤ A ⊔ B := inf_le_left.trans le_sup_left
    have t := strict (lt_of_le_of_ne lo (Ne.symm ne))
    exact t.ne (sub_eq_zero.mp h).symm
  exact le_antisymm
    (calc A ≤ A ⊔ B := le_sup_left
          _ = A ⊓ B := e
          _ ≤ B := inf_le_right)
    (calc B ≤ A ⊔ B := le_sup_right
          _ = A ⊓ B := e
          _ ≤ A := inf_le_left)

theorem distance_identity (f : L → M) (k : ℝ)
    (pure : ∀ X, val (f X) = k * val X) (A B : L) :
    rankDistance (f A) (f B) = k * rankDistance A B - 2 * lost f k A B := by
  rw [double_join, double_join, pure, pure]
  unfold lost
  ring

theorem loss_nonneg (f : L → M) (order : Monotone f) (k : ℝ)
    (pure : ∀ X, val (f X) = k * val X) (A B : L) : 0 ≤ lost f k A B := by
  unfold lost
  rw [← pure]
  exact sub_nonneg.mpr (strict.monotone (sup_le (order le_sup_left) (order le_sup_right)))

theorem contraction (f : L → M) (order : Monotone f) (k : ℝ)
    (pure : ∀ X, val (f X) = k * val X) (A B : L) :
    rankDistance (f A) (f B) ≤ k * rankDistance A B := by
  rw [distance_identity f k pure]
  linarith [loss_nonneg f order k pure A B]

theorem common_window (f : L → M) (k : ℝ)
    (pure : ∀ X, val (f X) = k * val X) (A B : L) :
    f A = f B ↔ k * rankDistance A B = 2 * lost f k A B := by
  rw [← sub_eq_zero (a := k * rankDistance A B), ← distance_identity f k pure]
  exact ⟨fun e => by rw [e]; simp [rankDistance], distance_zero _ _⟩

theorem zero_loss (f : L → M) (order : Monotone f) (k : ℝ)
    (pure : ∀ X, val (f X) = k * val X) (A B : L) :
    lost f k A B = 0 ↔ f A ⊔ f B = f (A ⊔ B) := by
  unfold lost
  rw [← pure, sub_eq_zero]
  constructor
  · intro h
    by_contra ne
    exact (strict (lt_of_le_of_ne (sup_le (order le_sup_left) (order le_sup_right)) ne)).ne h.symm
  · intro h
    rw [h]

theorem complement_distance (A B : L) (sum : A ⊔ B = ⊤) (meet : A ⊓ B = ⊥)
    (full : val (⊤ : L) = 1) (empty : val (⊥ : L) = 0) :
    rankDistance A B = 1 := by simp [rankDistance, sum, meet, full, empty]

end ThreeMarks
