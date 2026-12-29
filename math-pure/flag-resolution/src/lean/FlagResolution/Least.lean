module

public import FlagResolution.WindowTests

/-! # Stronger lower bound when each mixed intersection has minimum dimension -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory

def minimumAt (w : Draw) (c a b : ℝ) :=
  w.read (.T c a b) = max (w.read (.C c) + w.read (.A a) + w.read (.B b) - 2) 0

def minimal (h : ℝ) (w : Draw) :=
  minimumAt w 0 (-h) (-h) ∧ minimumAt w (-h) 0 (-h) ∧ minimumAt w (-h) (-h) 0

variable {h : ℝ} {w : Draw}

theorem sum_eq (hw : Balanced h w) (q : minimal h w) :
    s h w.read = max (2 * x h w.read - 1/2) 0 := by
  obtain ⟨a,b,c⟩ := q
  unfold minimumAt at a b c
  rw [s,cornerA,cornerB,cornerC,a,b,c,hw.a,hw.b,hw.c,hw.an,hw.bn,x,hw.c]
  generalize w.read (.C (-h)) = u
  rw [show 1/2+u+u-2=2*(u-1/2)-1/2 by ring,show u+1/2+u-2=2*(u-1/2)-1/2 by ring,
    show u+u+1/2-2=2*(u-1/2)-1/2 by ring]
  ring

theorem small_bound (hw : Balanced h w) (hp : 0 < h) (p : minimal h w) :
    6*z h w.read ≤ event 6 w := by
  let u := ranks hw hp
  have i : s h w.read * w.dim = max (2 * (u.r:ℝ) - u.n) 0 := by
    rw [sum_eq hw p,max_mul_of_nonneg _ _ w.dim_pos.le,zero_mul]
    congr 1
    unfold x u
    simp only [ranks,Int.cast_sub]
    linarith [hw.c,scale_id w (.C (-h)),scale_id w (.C 0),congrArg (fun v : ℝ => v * w.dim) hw.c]
  have k : 6*(u.r+max (2*u.r-u.n) 0-u.t) ≤
      if (6:ℤ) ≤ (w.dim:ℤ) then (w.dim:ℤ) else 0 := by
    have p := u.pos
    have m := u.even
    have t := u.tn
    have b := u.cost
    rw [max_def]
    split_ifs <;> omega
  have t := (Int.cast_le (R := ℝ)).mpr k
  have l := scale_event w 6
  simp only [Nat.cast_ofNat] at l
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_max,
    apply_ite Int.cast,Int.cast_zero,l] at t
  have e : 3*x h w.read*w.dim = 3*(u.r:ℝ) := (scaled hw hp).1
  have q : w.read (deep h)*w.dim = u.t := scale_id _ _
  apply le_of_mul_le_mul_right _ w.dim_pos
  unfold z
  linarith only [e,q,i,t]

theorem minimal_bound {P : Law} (hp : 0 < h) (e : fit h P)
    (a : ∀ᵐ ω ∂P.μ, minimal h (P.run ω)) : 6*m₂ h ≤ P.tail 6 :=
  ((z_mean hp e).mul 6).ae_le (event_report P 6)
    (((balance e).and a).mono fun _ j => small_bound j.1 hp j.2)

end FlagResolution.Window
