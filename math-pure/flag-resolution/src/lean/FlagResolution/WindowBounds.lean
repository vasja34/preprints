module

public import FlagResolution.WindowRanks

/-! # Linear tests on the possible dimension events -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory

def event (m : ℕ) (w : Draw) : ℝ := if m ≤ w.dim then 1 else 0

structure Bounds (x y z a b : ℝ) : Prop where
  low : 4*y+2*z ≤ a
  mix : 4*(y+z) ≤ a+(1/3)*b
  gap : 6*(y+z-x) ≤ b
  endgap : 6*(2*z-y) ≤ b

variable {d : ℤ}

theorem budget (u : Ranks d) :
    let Y := 3*u.r-u.p
    let Z := 3*u.r+u.p-3*u.t
    let A := if 4 ≤ d then d else 0
    let B := if 6 ≤ d then d else 0
    4*Y+2*Z ≤ 3*A ∧ 4*(Y+Z) ≤ 3*A+B ∧
      6*(Y+Z-3*u.r) ≤ 3*B ∧ 6*(2*Z-Y) ≤ 3*B := by
  obtain ⟨n,r,p,t,pos,even,nn,tn,cost,middle,overlap⟩ := u
  dsimp
  split_ifs <;> omega

theorem scale_event (w : Draw) (m : ℕ) :
    ((if (m:ℤ) ≤ (w.dim:ℤ) then (w.dim:ℤ) else 0):ℝ) = event m w * w.dim := by
  simp [event,ite_mul]

theorem bounds {h : ℝ} {w : Draw} (hw : Balanced h w) (hp : 0 < h) :
    Bounds (x h w.read) (y h w.read) (z h w.read) (event 4 w) (event 6 w) := by
  let u := ranks hw hp
  obtain ⟨l,i,g,k⟩ := budget u
  obtain ⟨r,a,b⟩ := scaled hw hp
  change 3*x h w.read*w.dim = 3*(u.r:ℝ) at r
  change 3*y h w.read*w.dim = 3*(u.r:ℝ)-u.p at a
  change 3*z h w.read*w.dim = 3*(u.r:ℝ)+u.p-3*u.t at b
  have s := scale_event w 4
  have t := scale_event w 6
  simp only [Nat.cast_ofNat] at s t
  constructor
  · have q := (Int.cast_le (R := ℝ)).mpr l
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,apply_ite Int.cast,Int.cast_zero,s] at q
    apply le_of_mul_le_mul_right _ w.dim_pos
    linarith
  · have q := (Int.cast_le (R := ℝ)).mpr i
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,apply_ite Int.cast,Int.cast_zero,s,t] at q
    apply le_of_mul_le_mul_right _ w.dim_pos
    linarith
  · have q := (Int.cast_le (R := ℝ)).mpr g
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,apply_ite Int.cast,Int.cast_zero,t] at q
    apply le_of_mul_le_mul_right _ w.dim_pos
    linarith
  · have q := (Int.cast_le (R := ℝ)).mpr k
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,apply_ite Int.cast,Int.cast_zero,t] at q
    apply le_of_mul_le_mul_right _ w.dim_pos
    linarith

end FlagResolution.Window
