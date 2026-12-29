module

public import HiddenDimension

@[expose] public section

namespace Reading
open ThreeLevels

theorem before : Fits 0 (2/10) 0 0 (1/10) (2/10) ∧
    8 * max ((2:ℝ)/10 - 0 - 1/10) 0 = 4/5 := by norm_num [Fits]

theorem after : Fits 0 (1/10) (1/10) 0 (1/10) (2/10) ∧
    8 * max ((1:ℝ)/10 - 0 - 1/10) 0 = 0 := by norm_num [Fits]

theorem rejected : ¬ Fits 0 0 (2/10) 0 (1/10) (2/10) := by norm_num [Fits]

theorem seven : Fits 0 (3/14) 0 (1/14) (1/14) (2/14) ∧
    8 * max ((3:ℝ)/14 - 1/14 - 1/14) 0 = 4/7 := by norm_num [Fits]

theorem weights :
    prob 0 (3/14) 0 (1/14) (1/14) (2/14) 7 = 4/7 ∧
    prob 0 (3/14) 0 (1/14) (1/14) (2/14) 2 = 1/7 ∧
    prob 0 (3/14) 0 (1/14) (1/14) (2/14) 3 = 2/7 := by
  unfold prob
  simp_rw [show ∀ i, dim (patterns i) = (![2,2,2,4,4,4,6,8] : Fin 8 → ℕ) i from congrFun pattern_dim]
  norm_num [intensity]

end Reading
