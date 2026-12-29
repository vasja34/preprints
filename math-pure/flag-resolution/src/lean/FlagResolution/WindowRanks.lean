module

public import FlagResolution.Balance

/-! # Reduction to four integer counts on each draw -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory

def x (h : ℝ) (R : Query → ℝ) := R (.C (-h)) - R (.C 0)
def s (h : ℝ) (R : Query → ℝ) := (1/3) * (R (cornerA h)+R (cornerB h)+R (cornerC h))
def y (h : ℝ) (R : Query → ℝ) := x h R - s h R
def z (h : ℝ) (R : Query → ℝ) := x h R + s h R - R (deep h)

structure Ranks (d : ℤ) where
  n : ℤ
  r : ℤ
  p : ℤ
  t : ℤ
  pos : 0 < d
  even : 2*n = d
  nn : 0 ≤ p
  tn : 0 ≤ t
  cost : 3*r-n ≤ t
  middle : 3*(2*r-n) ≤ p
  overlap : 2*p ≤ 3*t

variable {h : ℝ} {w : Draw} (hw : Balanced h w) (hp : 0 < h)

theorem scale_id (w : Draw) (i : Query) :
    w.read i * w.dim = w.count i := div_mul_cancel₀ _ w.dim_pos.ne'

theorem sum_lower (hw : Balanced h w) :
    3*(2*x h w.read-1/2) ≤ w.read (cornerA h)+w.read (cornerB h)+w.read (cornerC h) := by
  unfold x cornerA cornerB cornerC
  linarith [w.tri 0 (-h) (-h),w.tri (-h) 0 (-h),w.tri (-h) (-h) 0,
    hw.an,hw.bn,hw.a,hw.b,hw.c]

def ranks (hw : Balanced h w) (hp : 0 < h) : Ranks w.dim where
  n := w.count (.C 0)
  r := w.count (.C (-h))-w.count (.C 0)
  p := w.count (cornerA h)+w.count (cornerB h)+w.count (cornerC h)
  t := w.count (deep h)
  pos := by exact_mod_cast w.pos
  even := by
    have f := scale_id w (.C 0)
    rw [hw.c] at f
    exact_mod_cast (by linarith : 2*(w.count (.C 0):ℝ) = w.dim)
  nn := add_nonneg (add_nonneg (w.count_bounds _).1 (w.count_bounds _).1) (w.count_bounds _).1
  tn := (w.count_bounds _).1
  cost := by
    have a : 3*(w.read (.C (-h))-w.read (.C 0))-w.read (.C 0) ≤ w.read (deep h) := by
      unfold deep
      linarith [w.tri (-h) (-h) (-h),hw.an,hw.bn,hw.c]
    have y := mul_le_mul_of_nonneg_right a w.dim_pos.le
    simp only [sub_mul,mul_assoc,scale_id] at y
    exact_mod_cast y
  middle := by
    have a := sum_lower hw
    rw [← hw.c,x] at a
    have y := mul_le_mul_of_nonneg_right a w.dim_pos.le
    simp only [sub_mul,add_mul,mul_assoc,scale_id] at y
    exact_mod_cast y
  overlap := by
    have y := mul_le_mul_of_nonneg_right (disjoint_inside hw hp) w.dim_pos.le
    simp only [add_mul,mul_assoc,scale_id] at y
    exact_mod_cast y

include hw hp in
theorem scaled :
    let u := ranks hw hp
    3*x h w.read*w.dim = 3*(u.r:ℝ) ∧
    3*y h w.read*w.dim = 3*(u.r:ℝ)-u.p ∧
    3*z h w.read*w.dim = 3*(u.r:ℝ)+u.p-3*u.t := by
  simp only [ranks,y,z,x,s,Int.cast_sub,Int.cast_add]
  constructor
  · linarith [scale_id w (.C (-h)),scale_id w (.C 0)]
  constructor <;> linarith [scale_id w (.C (-h)),scale_id w (.C 0),
    scale_id w (cornerA h),scale_id w (cornerB h),scale_id w (cornerC h),scale_id w (deep h)]

/-- On one common event the nine single dimensions and all integer
constraints use the same two counts. -/
theorem reflected_counts {P : Law} (e : fit h P) (p : 0 < h) :
    ∀ᵐ ω ∂P.μ, let w := P.run ω
                ∃ v : Ranks w.dim, 0 ≤ v.r ∧ v.r ≤ v.n ∧
                  w.count (.A (-h)) = v.n+v.r ∧ w.count (.B (-h)) = v.n+v.r ∧
                  w.count (.C (-h)) = v.n+v.r ∧ w.count (.A 0) = v.n ∧
                  w.count (.B 0) = v.n ∧ w.count (.C 0) = v.n ∧
                  w.count (.A h) = v.n-v.r ∧ w.count (.B h) = v.n-v.r ∧
                  w.count (.C h) = v.n-v.r ∧ v.t = w.count (deep h) ∧
                  v.p = w.count (cornerA h)+w.count (cornerB h)+w.count (cornerC h) := by
  have lo : -h ∈ window h := by simp [window]
  have hi : h ∈ window h := by simp [window]
  have t : - -h ∈ window h := by simpa
  filter_upwards [balance e,ca e lo t,cb e lo t,ca e hi lo] with ω hw a b c
  simp only [neg_neg] at a b
  let w := P.run ω
  have eq (i j : Query) (q : w.read i = w.read j) : w.count i = w.count j := by
    have r := congrArg (fun x : ℝ => x*w.dim) q
    simp only [scale_id] at r
    exact_mod_cast r
  have sum (i j : Query) (q : w.read i + w.read j = 1) :
      w.count i + w.count j = (w.dim:ℤ) := by
    have r := congrArg (fun x : ℝ => x*w.dim) q
    simp only [add_mul,scale_id,one_mul] at r
    exact_mod_cast r
  have hl : w.count (.C 0) ≤ w.count (.C (-h)) :=
    Int.ofNat_le.mpr (Submodule.finrank_mono (w.C.desc (neg_nonpos.mpr p.le)))
  have e₀ := eq (.A 0) (.C 0) (hw.a.trans hw.c.symm)
  have e₁ := eq (.B 0) (.C 0) (hw.b.trans hw.c.symm)
  have x := eq (.A (-h)) (.C (-h)) hw.an
  have y := eq (.B (-h)) (.C (-h)) hw.bn
  have A := sum (.C (-h)) (.A h) a.1
  have B := sum (.C (-h)) (.B h) b.1
  have C := sum (.C h) (.A (-h)) c.1
  have half : 2*w.count (.C 0) = (w.dim:ℤ) := (ranks hw p).even
  have top := (w.count_bounds (.C (-h))).2
  refine ⟨ranks hw p,?_⟩
  dsimp only [ranks,w] at *
  omega

end FlagResolution.Window
