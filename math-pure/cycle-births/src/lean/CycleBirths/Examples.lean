module

public import CycleBirths.Schedule
public import CycleBirths.Switches
public import CycleBirths.Inverse

@[expose] public section
noncomputable section
namespace CycleBirths

namespace Reader

def rise := rankFormula 1 0 0 0 - rankFormula 0 0 0 0

theorem rows : rise = 1 := by norm_num [rise,rankFormula]

def lengthAtThree := rankFormula 3 0 3 (max (3-2) 0)

theorem image : lengthAtThree = 1 := by norm_num [lengthAtThree,rankFormula]

def swap := price 0 0 (-1) 5 2

theorem matching : swap = 4 := by norm_num [swap,price]

def residual : ℤ := 1*1 - (-1)*1

theorem pivot : residual = 2 := by norm_num [residual]

def flash := agree 8 3 1

theorem instrument : flash = 11 / 24 := by norm_num [flash,agree]

def isolation := isolated 4 3 1

theorem second : isolation = 0 := by norm_num [isolation,isolate_depth]

theorem selected : isolated 3 3 1 = 1 := by norm_num [isolate_depth]

theorem corner : (1:ℝ)-1-1+0 = -1 := by norm_num

theorem unit_direction : response 5 1 1 (1/2) = 5 := by norm_num [response]

theorem rearrangement :
    (min 2 1 + min 2 3:ℕ) + 1 = min 2 2 + min 2 2 := by decide

theorem closed_choice : (1:ℝ)/2+2/4+4/4 = 2 := by norm_num

theorem split_late : (2:ℝ) * (1/4+1/4) = 1 := by norm_num

theorem variance_excess : fluctuation 8 3 1 - fluctuation 8 1 1 = 1 / 3 := by
  norm_num [fluctuation,agree]

theorem last_test : tailBit (1/2) flash = 23/48 := by
  rw [median_reply,instrument]
  norm_num

end Reader

end CycleBirths
