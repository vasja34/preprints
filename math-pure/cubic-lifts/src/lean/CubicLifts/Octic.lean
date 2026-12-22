module

public import CubicLifts.CubicSign
public import CubicLifts.Flex

/-! A rational slope occurring at precisely one abscissa forces a square
value of the octic. This includes multiple roots of the slope equation. -/

@[expose] public section
namespace CubicLifts

variable {K : Type} [Field K]

def graph (c : K × K) (x : K) := x^3+c.1*x+c.2
def gradient (c : K × K) (x : K) := 3*x^2+c.1

def octic (c : K × K) (m : K) :=
  -(4*c.1^3 + 27*c.2^2)*(m^8 + 18*c.1*m^4 + 108*c.2*m^2 - 27*c.1^2)

def quotientCubic (a m r : K) : Cubic K :=
  let b := 9*r-4*m^2
  let c := b*r+6*a
  ⟨9,b,c,c*r-4*a*m^2⟩

def atPoint (P : Cubic K) (t : K) := P.a*t^3 + P.b*t^2 + P.c*t + P.d

theorem quotient_identity (c : K × K) (m r t : K) :
    slopeEquation c (-m,1) t =
      slopeEquation c (-m,1) r + (t-r)*atPoint (quotientCubic c.1 m r) t := by
  simp only [slopeEquation, atPoint, quotientCubic]
  ring

set_option maxHeartbeats 1000000 in
theorem octic_identity {c : K × K} {m r : K} (h : slopeEquation c (-m,1) r = 0) :
    (64*m^2)^2 * octic c m =
      (atPoint (quotientCubic c.1 m r) r)^2 * (quotientCubic c.1 m r).discr := by
  have eq : 4*c.2*m^2 = (3*r^2+c.1)^2 - 4*m^2*(r^3+c.1*r) := by
    simp only [slopeEquation] at h
    linear_combination -h
  calc
    _ = -(256:K)*(64*c.1^3*m^4 + 27*(4*c.2*m^2)^2)*
        (m^8+18*c.1*m^4+27*(4*c.2*m^2)-27*c.1^2) := by unfold octic; ring
    _ = _ := by
      rw [eq]
      simp only [atPoint, quotientCubic, Cubic.discr]
      ring

theorem single_square {p : ℕ} [Fact p.Prime] (h₂ : (2:ZMod p) ≠ 0)
    (h₃ : (3:ZMod p) ≠ 0) {c : ZMod p × ZMod p} {m r : ZMod p} (hm : m ≠ 0)
    (h : slopeEquation c (-m,1) r = 0) (hs : ¬ twoMarks c (-m,1)) : IsSquare (octic c m) := by
  let P := quotientCubic c.1 m r
  have hc : P.a ≠ 0 := by
    change (9:ZMod p) ≠ 0
    rw [show (9:ZMod p) = 3^2 by ring]
    exact pow_ne_zero _ h₃
  have hu : (-m, (1:ZMod p)).1 ≠ 0 := neg_ne_zero.mpr hm
  have sq : IsSquare ((64*m^2)^2 * octic c m) := by
    rw [octic_identity h]
    by_cases hr : atPoint P r = 0
    · rw [hr, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul]
      exact IsSquare.zero
    refine (IsSquare.sq _).mul (cubic_sign P hc ?_)
    intro t ht
    have heq : slopeEquation c (-m,1) t = 0 := by
      rw [quotient_identity c m r, h, show atPoint (quotientCubic c.1 m r) t = 0 from ht]
      ring
    obtain ⟨y,hy⟩ := slope_point h₂ hu h
    obtain ⟨z,hz⟩ := slope_point h₂ hu heq
    exact hs ⟨(r,y),(t,z),hy,hz,fun e => hr (by change r = t at e; rw [e]; exact ht)⟩
  have h64 : (64:ZMod p) ≠ 0 := by
    rw [show (64:ZMod p) = 2^6 by ring]
    exact pow_ne_zero _ h₂
  have h0 := pow_ne_zero 2 (mul_ne_zero h64 (pow_ne_zero 2 hm))
  have he := sq.div (IsSquare.sq (64*m^2))
  rw [mul_div_cancel_left₀ _ h0] at he
  exact he

end CubicLifts
