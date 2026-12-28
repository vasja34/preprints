module

public import LocalPrices.Trace
public import LocalPrices.Planes
public import LocalPrices.Certificate

@[expose] public section
noncomputable section
namespace LocalPrices

namespace Reader

def price (a b : ℚ) := b/a

def step (n d D : ℤ) : ℤ × ℤ := (n*d-D-d,n*d-D)

def low : ℚ := (5*(2/5)^2+8*(3/8)^2)/5

def graph : ℚ := (16*low-4)*5/13

def relative : ℚ := (price 2 5-price 5 12)/price 2 5

theorem inside : price 5 12 = 12 / 5 := by norm_num [price]
theorem outside : price 2 5 = 5 / 2 := by norm_num [price]
theorem backward : step 4 5 13 = (2, 7) := by norm_num [step]
theorem square : low = 77 / 200 := by norm_num [low]
theorem quantum : graph = 54 / 65 := by norm_num [graph,low]
theorem lost : relative = 1 / 25 := by norm_num [relative,price]

theorem three_cases : low - 5/13 = 1/2600 ∧ graph-140/169 = 2/845 ∧
    low < 2/5 := by norm_num [graph,low]

theorem tilted : ( (2:ℚ)*(1/2)^2+3*(1/3)^2 )/2=5/12 ∧
    5*(2/5:ℚ)^2/2=2/5 := by norm_num

theorem rise : (16/91:ℚ)/60=4/1365 ∧
    (4/1365:ℚ)/((1/3+4/1365)*(1-1/3))=2/153 := by norm_num

end Reader
end LocalPrices
