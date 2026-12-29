module

public import FlagResolution.Region
public import FlagResolution.IntegralBounds

/-! # Rational sign tests for the transition in dimension -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open Estimates

def rise (h : ℝ) := span (3*h)-2*span h
def other (h : ℝ) := 2*span (3*h)-3*span (2*h)+span h
def difference (h : ℝ) := rise h - other h

def left := (628489:ℝ)/1000000
def right := (628490:ℝ)/1000000

theorem positive_left : 0 < left := by norm_num [left]
theorem separation : left < right := by norm_num [left,right]

theorem rise_pos : 0 < rise left := by
  have t : 2*Estimates.primitive (2*6) left < Estimates.primitive (2*6+1) (3*left) := by
    norm_num [left,Estimates.primitive,Nat.factorial]
  have a := positive_left
  unfold rise
  linarith [(span_bounds a 6).2,(span_bounds (by positivity : 0 < 3*left) 6).1,
    mul_lt_mul_of_pos_left t c_pos]

theorem rise_neg : rise right < 0 := by
  have t : Estimates.primitive (2*6) (3*right) < 2*Estimates.primitive (2*6+1) right := by
    norm_num [right,Estimates.primitive,Nat.factorial]
  have a := positive_left.trans separation
  unfold rise
  linarith [(span_bounds a 6).1,(span_bounds (by positivity : 0 < 3*right) 6).2,
    mul_lt_mul_of_pos_left t c_pos]

theorem other_neg : other left < 0 := by
  have t : 2*Estimates.primitive (2*3) (3*left) + Estimates.primitive (2*3) left <
      3*Estimates.primitive (2*3+1) (2*left) := by norm_num [left,Estimates.primitive,Nat.factorial]
  have a := positive_left
  unfold other
  linarith [(span_bounds a 3).2,(span_bounds (by positivity : 0 < 2*left) 3).1,
    (span_bounds (by positivity : 0 < 3*left) 3).2,mul_lt_mul_of_pos_left t c_pos]

end FlagResolution.Window
