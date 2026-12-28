module

public import RankPrediction.Adaptive
public import RankPrediction.Surcharge
public import RankPrediction.Greedy
public import RankPrediction.Circuit

@[expose] public section
noncomputable section
namespace RankPrediction

namespace Reader

def half : ℝ := (0+1)/2
def thirds : ℝ := 1-1/3
def gap : ℝ := tent (1/4) (1/2) (1/3)
def width : ℝ := 1/(1/4) + 1/(1/2) + 1
def premium : ℝ := width + 16
def recovered (x : ℝ) := 1/8 * atom (1/4) x + 3/8 * atom (1/12) x
def tight : ℝ := |atom (1/16) (1/16) - recovered (1/16)|

theorem table_cost : Reader.half = 1 / 2 := by norm_num [half]
theorem law_cost : Reader.thirds = 2 / 3 := by norm_num [thirds]
theorem middle_check : Reader.gap = 1 / 18 := by norm_num [gap,tent]
theorem measured : Reader.width = 7 := by norm_num [width]
theorem with_extra : Reader.premium = 23 := by norm_num [premium,width]
theorem exact_error : Reader.tight = 1 / 32 := by norm_num [tight,recovered,atom,min_def]

theorem first_bend : tent 0 (1/4) (1/8) = 1/16 := by norm_num [tent]
theorem rejected : tent (1/4) 1 (1/2) = 1/6 := by norm_num [tent]
theorem split_payment : share (3/4) (1/4) 1 = 1/4 := by norm_num [share,min_def]
theorem precise_fit : recovered (1/4) = 1/16 ∧ recovered (1/2) = 1/16 ∧
    recovered 1 = 1/16 := by norm_num [recovered,atom,min_def]
theorem two_medium : 2 * extra (1/2) (1/4) = 1/2 := by norm_num [extra,max_def]
theorem three_demands : 1 < 3 * extra (1/2) 0 := by norm_num [extra,max_def]
theorem line_at_five : |(10/16:ℝ) - (8/16+10/16)/2|/5 = 1/80 := by norm_num
theorem payment_example : intercept (10/16) 6 (1/16) = 1/4 := by norm_num [intercept]

end Reader

end RankPrediction
