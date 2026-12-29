module

public import FlagResolution.Critical

/-! # A linear remainder bounds the frequency of the exceptional intersection -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory

def special (h : ℝ) (w : Draw) := w.dim = 4 ∧ w.count (deep h) = 1 ∧
  w.count (cornerA h)+w.count (cornerB h)+w.count (cornerC h) = 1

theorem remainder {d : ℤ} (u : Ranks d) :
    let Y := 3*u.r-u.p
    let Z := 3*u.r+u.p-3*u.t
    let A := if 4 ≤ d then d else 0
    let B := if 6 ≤ d then d else 0
    let R := if d=4 ∧ u.t=1 ∧ u.p=1 then d else 0
    0 ≤ R-4*Z+2*B ∧ R-4*Z+2*B ≤ 2*(3*A+B-4*(Y+Z)) := by
  obtain ⟨n,r,p,t,pos,even,nn,tn,cost,middle,overlap⟩ := u
  dsimp
  split_ifs <;> omega

open scoped Classical in
def mark (h : ℝ) (w : Draw) : ℝ := if special h w then 1 else 0

theorem mark_scale {h : ℝ} {w : Draw} (hw : Balanced h w) (hp : 0 < h) :
    let u := ranks hw hp
    ((if (w.dim:ℤ)=4 ∧ u.t=1 ∧ u.p=1 then (w.dim:ℤ) else 0):ℝ) = mark h w * w.dim := by
  classical
  have e : ((w.dim:ℤ)=4) ↔ w.dim=4 := by omega
  simp only [ranks,mark,special,e]
  split <;> rename_i v <;> simp [v]

def residual (h : ℝ) (w : Draw) := mark h w - 12*z h w.read + 2*event 6 w
def distance (h : ℝ) (w : Draw) :=
  event 4 w + (1/3)*event 6 w - 4*(y h w.read + z h w.read)

theorem hidden_bounds {h : ℝ} {w : Draw} (hw : Balanced h w) (hp : 0 < h) :
    0 ≤ residual h w ∧ residual h w ≤ 6*distance h w := by
  let u := ranks hw hp
  obtain ⟨l,g⟩ := remainder u
  have s := scale_event w 4
  have t := scale_event w 6
  simp only [Nat.cast_ofNat] at s t
  have m : ((if (w.dim:ℤ)=4 ∧ u.t=1 ∧ u.p=1 then (w.dim:ℤ) else 0):ℝ) =
      mark h w * w.dim := mark_scale hw hp
  have a : 3*y h w.read*w.dim = 3*(u.r:ℝ)-u.p := (scaled hw hp).2.1
  have b : 3*z h w.read*w.dim = 3*(u.r:ℝ)+u.p-3*u.t := (scaled hw hp).2.2
  have i := (Int.cast_le (R := ℝ)).mpr l
  have j := (Int.cast_le (R := ℝ)).mpr g
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,apply_ite Int.cast,
    Int.cast_zero,s,t,m] at i j
  unfold residual distance
  constructor <;> apply le_of_mul_le_mul_right _ w.dim_pos <;> linarith only [a,b,i,j]

end FlagResolution.Window
