module

public import GaussianGroups.Limits

@[expose] public section
noncomputable section
namespace GaussianGroups

namespace Reader

def triple : ℝ := (2/4-1/4)^2 + (1/4-2/4)^2

theorem triple_value : triple = 1 / 8 := by norm_num [triple]

theorem larger_root : (2*2/(4+2)^2:ℝ) = 1/9 := by norm_num

def four : ℝ := (5-5*2+6)/6

theorem four_value : four = 1 / 6 := by norm_num [four]

def six : ℝ := ((21:ℝ)/2-7*3+12)/12

theorem six_value : six = 1 / 8 := by norm_num [six]

def overlap : ℝ := ((1/2)*1+(1/3)*3)/6

theorem overlap_value : overlap = 1 / 4 := by norm_num [overlap]

theorem fair_lights : (1/6+1/2+1/3:ℝ) = 1 ∧
    ((1/2)*2+(1/3)*3:ℝ) = 2 ∧ ((1/2)*4+(1/3)*9:ℝ) = 5 := by norm_num

theorem six_lights : (1/8+4/8+3/8:ℝ) = 1 ∧
    ((4/8)*3+(3/8)*4:ℝ) = 3 ∧ ((4/8)*3+(3/8)*6:ℝ) = 15/4 := by norm_num

theorem wrong_guess : (1/16:ℝ) < four ∧ four < (1/5:ℝ) := by norm_num [four]

def lower : ℝ := 1-8/8+((8:ℕ).choose 2:ℝ)/8^2-((8:ℕ).choose 3:ℝ)/8^3
def upper : ℝ := 1-8/8+((8:ℕ).choose 2:ℝ)/8^2-(3/8)*((8:ℕ).choose 3:ℝ)/8^3

theorem lower_value : lower = 21 / 64 := by norm_num [lower,Nat.choose]

theorem upper_value : upper = 203 / 512 := by norm_num [upper,Nat.choose]

theorem finite_rank {rank F : ℝ} (h : 1-rank ≤ F)
    (bound : F ≤ 1/10^49 + 1/1000 + (19/1000)*(122/10)/34) :
    992/1000 < rank := by linarith

theorem finite_probability {p : ℝ} (h : p ≤ 4/1300+2/2900) :
    p < 4/1000 := by linarith

theorem changed_reference {F P : ℝ} (h : F ≤ 823/1000) (k : P ≤ 361/100000) :
    P < 1-F := by linarith

theorem failed_estimate {F P : ℝ} (h : 1500 < F) (k : 0 ≤ P) :
    ¬ P < 1-F := by linarith

def atFour (i : Fin 4) : ℝ := if i=0 then 5 else if i=1 then 3 else if i=2 then 2 else 1

theorem counter_tie :
    (∑ i, trim atFour 2 i) + 3*(2:ℝ) = 10 ∧
    (∑ i, atFour i) = 11 := by
  norm_num [Fin.sum_univ_succ,trim,atFour]

end Reader

end GaussianGroups
