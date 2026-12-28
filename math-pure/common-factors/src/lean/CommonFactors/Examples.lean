module

public import CommonFactors.Budget
public import CommonFactors.Prices

@[expose] public section
noncomputable section
namespace CommonFactors

namespace Reader

def width (n : ℕ) : ℕ := 14*n+2
def forced (n : ℕ) : ℕ := 20*n+3
def ceiling : ℝ := (1-(1/2:ℝ)^3)/12
def floor (n : ℕ) : ℝ := ceiling - (1/2:ℝ)^3/(6*(n:ℝ)^2)
def defect : ℝ := 1/8 - reading (1/4) (1/8)

theorem two_cost : width 2 = 30 := by norm_num [width]
theorem strict_cost : forced 2 = 43 := by norm_num [forced]
theorem cap : ceiling = 14/192 := by norm_num [ceiling]
theorem one : floor 1 = 10/192 := by norm_num [floor,ceiling]
theorem two : floor 2 = 13/192 := by norm_num [floor,ceiling]
theorem four : floor 4 = 55/768 := by norm_num [floor,ceiling]
theorem eight : floor 8 = 223/3072 := by norm_num [floor,ceiling]
theorem exact : defect = 1/128 := by norm_num [defect,reading,share]

theorem order : floor 1 < 1/16 ∧ 1/16 < floor 2 ∧ floor 2 < ceiling := by
  norm_num [floor,ceiling]

theorem unequal : (6:ℝ)^3+2^3 > 2*4^3 := by norm_num

theorem no_charge : reading (1/4) (1/4) = 1/4 := by norm_num [reading,share]

end Reader
end CommonFactors
