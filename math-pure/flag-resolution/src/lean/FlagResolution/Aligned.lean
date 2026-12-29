module

public import FlagResolution.SharpPhase

/-! # A single triple of cuts follows the extremal error across radii -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Scores

def index (m : ℕ) := (m-2)/4
def splitPart (m : ℕ) := ((index m : ℝ)+1/2)/m
def singleCut (m : ℕ) (s : ℝ) := -((1-2*splitPart m)*s)
def doubleCut (m : ℕ) (s : ℝ) := -(splitPart m*s)

variable {m : ℕ} {r s y : ℝ}

theorem align_bounds (h : 6 ≤ m) :
    (0:ℝ) < splitPart m ∧ splitPart m ≤ 1/4 ∧
      0 ≤ 1/4-splitPart m ∧ 1/4-splitPart m ≤ 3/(4*m) := by
  have a : 4*(index m:ℝ) + 2 ≤ m := by exact_mod_cast (by unfold index;omega : 4*index m+2 ≤ m)
  have b : (m:ℝ) ≤ 4*(index m:ℝ) + 5 := by exact_mod_cast (by unfold index;omega : m ≤ 4*index m+5)
  have l : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have k : splitPart m ≤ 1/4 := (div_le_iff₀ l).mpr (by linarith)
  refine ⟨by unfold splitPart; positivity,k,sub_nonneg.mpr k,?_⟩
  unfold splitPart
  field_simp
  linarith

theorem align (h : 6 ≤ m) (w : |y| < 2) :
    let q := splitPart m
    let p := 1/2+q*y
    let x := (1-2*q)*(m+y)
    0 ≤ p ∧ p < 1 ∧ index m + p < m ∧
      (index m:ℝ)+1 ≤ x ∧ x < m ∧
      2*(p-(2+y)/4)^2 ≤ 9/(2*(m:ℝ)^2) := by
  dsimp only
  obtain ⟨u,v,l,b⟩ := align_bounds h
  have t : (6:ℝ) ≤ m := by exact_mod_cast h
  have c : 4*(index m:ℝ) + 2 ≤ m := by exact_mod_cast (by unfold index;omega : 4*index m+2 ≤ m)
  obtain ⟨yl,yu⟩ := abs_lt.mp w
  have a := mul_lt_mul_of_pos_left yl u
  have d := mul_lt_mul_of_pos_left yu u
  have k : (m:ℝ)*splitPart m = index m + 1/2 := by
    unfold splitPart
    field_simp
  have m4 : (1:ℝ) ≤ index m := by exact_mod_cast (by unfold index;omega : 1 ≤ index m)
  refine ⟨by linarith,by linarith,by linarith,?_,?_,?_⟩
  · have z := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-2*splitPart m by linarith)
      (show 0 ≤ (m:ℝ)+y by linarith)
    linarith
  · linarith
  · have q := mul_le_mul (show (1/4-splitPart m)^2 ≤ (3/(4*(m:ℝ)))^2 by gcongr)
      (show y^2 ≤ (2:ℝ)^2 by simpa using sq_le_sq.mpr (by simpa using w.le : |y| ≤ |(2:ℝ)|))
      (sq_nonneg y) (sq_nonneg _)
    rw [show 9/(2*(m:ℝ)^2) = 2*((3/(4*(m:ℝ)))^2 * 2^2) by ring]
    linarith

end FlagResolution.Phase
