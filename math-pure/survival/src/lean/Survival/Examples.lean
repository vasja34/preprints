module

public import Survival.Recovery

@[expose] public section
noncomputable section
namespace Survival

namespace Reader

def early := shiftedLength 3 1 2

theorem early_reading : early = 1 := by decide

def late := shiftedLength 3 3 2

theorem late_reading : late = 0 := by decide

def merged := shiftedLength 3 1 4 + shiftedLength 3 3 4

theorem both_at_four : merged = 4 := by decide

def shifted := remaining 3 1 3

theorem eliminate : shifted = 2 := by decide

def half : ℝ := |(0:ℝ)-(1/2)|+|1-1/2|+|1-1/2|+|0-1/2|

theorem two_errors : half = 2 := by norm_num [half]

def delay := remaining 4 2 2

theorem no_light : delay = 0 := by decide

theorem next_light : remaining 4 2 3 = 1 := by decide

theorem total_is_known : middle 3 10 10 = 3 := by
  norm_num [middle,bottom]

theorem fourth_layer : estimate 2 0 0 6 4 = 1 := by
  norm_num [estimate]

theorem second_branch : estimate 1 0 0 3 0 = 1 := by
  norm_num [estimate,clip]

theorem end_early : shiftedLength 3 1 6 = 3 := by decide

theorem end_late : shiftedLength 3 3 6 = 3 := by decide

theorem second_example : remaining 3 3 3 = 0 := by decide

theorem endpoint_distance :
    ∑ k ∈ Finset.range 6, |oldProfile 0 3 1 (k+1) - oldProfile 1 3 1 (k+1)| = 4 := by
  have h := relocation_distance (d := 1) (h := 3) (by decide)
  norm_num at h
  exact h

theorem pair_charge : (3:ℕ)*3+1 = 10 := by decide

theorem shift_coefficient : (8:ℤ)*2+(8-2)*8 = 64 := by decide

theorem short_gain : (1:ℝ) - 1/100 = 99/100 := by norm_num

end Reader

end Survival
