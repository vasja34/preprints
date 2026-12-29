module

public import CopulaIntervals

@[expose] public section

namespace RookExercise
open OrderSeven

def lower (drop : Bool) : Table := fun i j =>
  if drop ∧ i = 5 ∧ j = 2 then 1 else peak i j / 2

def raised : Table := fun i j =>
  if i = 3 ∧ j = 4 then 3 else (peak i j + 1) / 2

theorem contains_peak (drop : Bool) : Encloses (lower drop) raised := by
  intro i j _ _
  unfold lower raised
  split
  · rename_i h
    obtain ⟨_,rfl,rfl⟩ := h
    decide
  · constructor
    · omega
    · split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := h
        decide
      · omega

theorem upper_only : ¬HasPermutation (lower false) raised := by
  rw [repair_test _ _ (contains_peak false)]
  unfold Opens
  decide +kernel

theorem both_changes : HasPermutation (lower true) raised := by
  rw [repair_test _ _ (contains_peak true)]
  unfold Opens
  decide +kernel

theorem odd_impossible : ¬ ∃ g, OrderFiftyFour.Whole 3 g := by
  rw [OrderFiftyFour.exact_scales (by decide : (0:ℤ) < 3)]
  decide

theorem two_copies : ∃ g, OrderFiftyFour.Whole 2 g :=
  (OrderFiftyFour.exact_scales (by decide : (0:ℤ) < 2)).mpr (by decide)

end RookExercise
