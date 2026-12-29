module

public import FlagResolution.LadderCap
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Exact rational comparisons at the second and third Gaussian cuts -/

@[expose] public section
noncomputable section
namespace FlagResolution.Reader
open Real Estimates

theorem normal_constant : 0.398942 < c₀ ∧ c₀ < 0.398943 := by
  have r : 0 < √(2*π) := by positivity
  have l : 0 < 2*π := by positivity
  have s := Real.sq_sqrt l.le
  rw [c₀,← one_div,lt_div_iff₀ r,div_lt_iff₀ r]
  constructor
  · nlinarith [Real.pi_lt_d6]
  · nlinarith [Real.pi_gt_d6]

theorem two : 0.0227 < Q 2 := by
  have h := (span_bounds (show (0:ℝ) < 2 by norm_num) 5).2
  have v : Estimates.primitive (2*5) 2 < 1.1963 := by
    norm_num [Estimates.primitive,Nat.factorial]
  unfold span at h
  linarith [mul_lt_mul_of_pos_left v c_pos,normal_constant.2]

theorem three : Q 3 < 0.0014 := by
  have h := (span_bounds (show (0:ℝ) < 3 by norm_num) 8).1
  have v : 1.24988 < Estimates.primitive (2*8+1) 3 := by
    norm_num [Estimates.primitive,Nat.factorial]
  unfold span at h
  linarith [mul_lt_mul_of_pos_left v c_pos,normal_constant.1]

end FlagResolution.Reader
