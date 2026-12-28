module

public import TwoThresholds.Axes
public import TwoThresholds.Repair
public import TwoThresholds.Envelope
public import TwoThresholds.Slots
public import TwoThresholds.Stability

@[expose] public section
noncomputable section
namespace TwoThresholds


namespace Reader

def scalar : ℝ := 1-7/9
def linear : ℝ := 1-5/7
def top : ℕ := 3*6+5*2
def weight : ℝ := (9*(3/4)-2)/5
def privateSize : ℕ := 3*3*3
def value : ℝ := 7*(3/4)-2*0

theorem scalar_threshold : scalar = 2 / 9 := by norm_num [scalar]
theorem linear_threshold : linear = 2 / 7 := by norm_num [linear]
theorem high_count : top = 28 := by decide
theorem share : weight = 19 / 20 := by norm_num [weight]
theorem size : privateSize = 27 := by decide
theorem violated : value = 21 / 4 := by norm_num [value]
theorem point : scalar < 1/4 ∧ 1/4 < linear := by norm_num [scalar,linear]
theorem separation : linear-scalar=4/63 := by norm_num [linear,scalar]
theorem north : 21+privateSize+8 = 56 := by decide
theorem edge : facet (5/7) 0=1 ∧ facet (7/9) (2/9)=1 := by norm_num [facet]
theorem first_cut : left_break (9/10)=15/41 := by norm_num [left_break]
theorem last_cut : right_break (9/10)=21/31 := by norm_num [right_break]
theorem chamber : facet (3/4) (1/8)=1 := by norm_num [facet]

end Reader
end TwoThresholds
