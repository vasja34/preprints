module

public import CommonBounds.Identify

/-! # A polynomial change to the diagonal with three prescribed end data -/

@[expose] public section
noncomputable section
namespace CommonBounds

structure Pulse where
  h : ℝ
  A : ℝ
  B : ℝ
  C : ℝ

namespace Pulse

variable (p : Pulse) (z t : ℝ)

def poly := z^3*(p.A + p.B*(1-z) + p.C*(1-z)^2)
def half := z^2*(3*(p.A + p.B*(1-z) + p.C*(1-z)^2) - z*(p.B+2*p.C*(1-z)))/2
def curve := z*(3*(p.A + p.B*(1-z) + p.C*(1-z)^2) - 3*z*(p.B+2*p.C*(1-z)) + p.C*z^2)
def third := 3*(p.A + p.B*(1-z) + p.C*(1-z)^2) - 9*z*(p.B+2*p.C*(1-z)) + 9*p.C*z^2

def height := p.h^3*p.A
def tilt := p.h^2*(3*p.A-p.B)/2
def rate := p.h*(3*p.A-3*p.B+p.C)
def start := 3/8-p.h
def scale := (t-p.start)/p.h

structure Valid (p : Pulse) : Prop where
  pos : 0 < p.h
  small : p.h ≤ 1/8
  a : 0 < p.A
  b : 0 ≤ p.B
  c : 0 ≤ p.C
  bend : 3*(p.A+p.B+4*p.C) ≤ 8*tileRate
  last : 0 ≤ p.rate
  gate : ∀ ⦃z⦄, 0 ≤ z → z ≤ 1 → 0 ≤ 8*p.h*p.poly z + 2*p.half z

theorem poly_deriv : HasDerivAt p.poly (2*p.half z) z := by
  have i := hasDerivAt_id' z
  have j := i.const_sub 1
  convert (i.pow 3).mul (((j.const_mul p.B).const_add p.A).add ((j.pow 2).const_mul p.C)) using 1
  · rfl
  unfold half
  simp only [Pi.pow_apply, Pi.add_apply]
  ring

theorem half_deriv : HasDerivAt p.half (p.curve z) z := by
  have i := hasDerivAt_id' z
  have j := i.const_sub 1
  have q := ((j.const_mul p.B).const_add p.A).add ((j.pow 2).const_mul p.C)
  have u := i.mul ((j.const_mul (2*p.C)).const_add p.B)
  convert ((i.pow 2).mul ((q.const_mul 3).sub u)).div_const 2 using 1
  · rfl
  unfold curve
  simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

theorem curve_deriv : HasDerivAt p.curve (p.third z) z := by
  have i := hasDerivAt_id' z
  have j := i.const_sub 1
  have q := ((j.const_mul p.B).const_add p.A).add ((j.pow 2).const_mul p.C)
  have u := (i.const_mul 3).mul ((j.const_mul (2*p.C)).const_add p.B)
  convert i.mul (((q.const_mul 3).sub u).add ((i.pow 2).const_mul p.C)) using 1
  · rfl
  unfold third
  simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

def patchD := p.h^3 * p.poly (p.scale t)
def patchK := p.h^2 * p.half (p.scale t)
def patchR := p.h * p.curve (p.scale t)

theorem scale_deriv : HasDerivAt p.scale (1/p.h) t :=
  ((hasDerivAt_id' t).sub_const p.start).div_const p.h

variable {p} (g : p.Valid)

theorem Valid.base (g : p.Valid) : 1/4 ≤ p.start := by
  unfold start
  linarith [g.small]

theorem Valid.width (g : p.Valid) : p.start < 3/8 := sub_lt_self _ g.pos

theorem Valid.unit (g : p.Valid) {x : ℝ} (l : p.start ≤ x) (r : x ≤ 3/8) : UnitPt (p.scale x) := by
  exact ⟨div_nonneg (sub_nonneg.mpr l) g.pos.le,
    (div_le_iff₀ g.pos).mpr (by unfold start; linarith only [r])⟩

theorem Valid.endpoint (g : p.Valid) : p.scale (3/8) = 1 := by
  unfold scale start
  rw [sub_sub_cancel,div_self g.pos.ne']

theorem Valid.bounded (g : p.Valid) (i : UnitPt z) : p.third z ≤ 8*tileRate := by
  have v := sub_nonneg.mpr i.2
  have w := sub_le_self 1 i.1
  have a : (1-z)^2 ≤ 1 := by nlinarith only [v,w]
  have b : z^2 ≤ 1 := by nlinarith only [i.1,i.2]
  unfold third
  linarith only [g.bend,mul_le_mul_of_nonneg_left w g.b,mul_le_mul_of_nonneg_left a g.c,
    mul_le_mul_of_nonneg_left b g.c,
    mul_nonneg i.1 (add_nonneg g.b (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) g.c) v))]

include g in
theorem patch_level : Smooth 1 p.patchD (fun x => 2*p.patchK x) := by
  have d (x : ℝ) : HasDerivAt p.patchD (2*p.patchK x) x := by
    convert ((p.poly_deriv (p.scale x)).comp x (p.scale_deriv x)).const_mul (p.h^3) using 1
    · rfl
    unfold patchK
    field_simp [g.pos.ne']
  exact ⟨continuous_iff_continuousAt.mpr fun x => (d x).continuousAt,fun _ _ _ => d _⟩

include g in
theorem patch_slope : Smooth 1 p.patchK p.patchR := by
  have d (x : ℝ) : HasDerivAt p.patchK (p.patchR x) x := by
    convert ((p.half_deriv (p.scale x)).comp x (p.scale_deriv x)).const_mul (p.h^2) using 1
    · rfl
    unfold patchR
    field_simp [g.pos.ne']
  exact ⟨continuous_iff_continuousAt.mpr fun x => (d x).continuousAt,fun _ _ _ => d _⟩

include g in
theorem patch_rate : Smooth 1 p.patchR (fun x => p.third (p.scale x)) := by
  have d (x : ℝ) : HasDerivAt p.patchR (p.third (p.scale x)) x := by
    convert ((p.curve_deriv (p.scale x)).comp x (p.scale_deriv x)).const_mul p.h using 1
    · rfl
    field_simp [g.pos.ne']
  exact ⟨continuous_iff_continuousAt.mpr fun x => (d x).continuousAt,fun _ _ _ => d _⟩

end Pulse
end CommonBounds
