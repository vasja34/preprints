module

public import HiddenBoxes.Limits

@[expose] public section
noncomputable section
namespace HiddenBoxes


namespace Reader
theorem hand : raw true true true 8 8 8 = 514 ∧ raw true true true 9 8 8 = 576 ∧
    raw true true true 9 9 8 = 648 ∧ raw true true true 9 9 9 = 729 := by
  norm_num [raw,D,L,H]

def positive : ℝ := 729 + 3*576
def negative : ℝ := 514 + 3*648
def signed : ℝ := positive-negative
def price (j : ℕ) : ℝ := 8/2^j

theorem plus_total : positive = 2457 := by norm_num [positive]
theorem minus_total : negative = 2458 := by norm_num [negative]
theorem defect : signed = -1 := by norm_num [signed,plus_total,minus_total]
theorem pair_failed : (17:ℝ)/4097 ≠ 16/4096 := by norm_num
theorem interior : price 3 = 1 := by norm_num [price]
theorem boundary : price 0 = 8 := by norm_num [price]

theorem incomplete (t : ℝ) (h : t < 1) : signed + t < 0 := by linarith [defect]

theorem calibration (a b c : Bool) :
    8*HiddenBoxes.price a b c =
      price ((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)) := by
  cases a <;> cases b <;> cases c <;> norm_num [HiddenBoxes.price,price,high,ends]

end Reader
end HiddenBoxes
