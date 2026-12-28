module

public import OneTail.Decision

@[expose] public section
noncomputable section
namespace OneTail

namespace Reader

def both (d : ℕ) := 180+2*d
def either (d : ℕ) := 540-2*d
def later (d : ℕ) := 450-d
def image (d : ℕ) := 990-d
def left (a b : ℕ) := a+b

theorem overlap : both 30 = 240 := by norm_num [both]
theorem sum : either 30 = 480 := by norm_num [either]
theorem repeat_test : later 30 = 420 := by norm_num [later]
theorem changed : image 30 = 960 := by norm_num [image]
theorem unbalanced : left 3 2 = 5 := by norm_num [left]
theorem baseline : image 0 = 990 := by norm_num [image]

theorem price (d : ℕ) (a : d ≤ 44) :
    (both d : ℝ)/720 = 1/4 + (d:ℝ)/360 ∧
    (either d : ℝ)/720 = 3/4 - (d:ℝ)/360 ∧
    (later d : ℝ)/720 = 5/8 - (d:ℝ)/720 ∧
    (image d : ℝ)/720 = 3/2 - (1/8 + (d:ℝ)/720) := by
  unfold both either later image
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem small_table : left (3-1) 2 = 4 ∧ left 3 (2-1) = 4 ∧ 3 ≠ (2:ℕ) := by
  norm_num [left]

end Reader
end OneTail
