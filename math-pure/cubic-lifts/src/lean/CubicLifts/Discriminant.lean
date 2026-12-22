module

public import CubicLifts.OtherBlocks

/-! A translated monic cubic has two small coefficients at a contact.
Varying both of them by a square-zero digit gives the exact row formula. -/

@[expose] public section
namespace CubicLifts

variable {R : Type} [CommRing R]

def disc (b j f : R) : R := b^2*j^2-4*j^3-4*b^3*f-27*f^2+18*b*j*f
def lineDisc (c : R × R) (m t : R) := disc (-m^2) (c.1-2*m*t) (c.2-t^2)
def linePoint (m t x : R) := (x,m*x+t)

theorem translated (c : R × R) (m t x : R) :
    lineDisc c m t = disc (3*x-m^2) (jet c (-m,1) (linePoint m t x))
      (cubic c (linePoint m t x)) := by
  simp only [lineDisc,disc,linePoint,jet,cubic]
  ring

theorem disc_contact {c P : R × R} {m : R} (h : contact c (-m,1) P) :
    lineDisc c m (phase (-m,1) P) = 0 := by
  have e : linePoint m (phase (-m,1) P) P.1 = P := by
    ext <;> simp [linePoint,phase]
  rw [translated _ _ _ P.1,e,h.1,h.2]
  simp [disc]

theorem disc_delta {b j f ε : R} (hε : ε^2 = 0) (hj : ε*j = 0) (hf : ε*f = 0) (v w : R) :
    disc b (j+ε*v) (f+ε*w) = disc b j f + ε*(-4*b^3*w) := by
  have e₁ : (j+ε*v)^2 = j^2 := by linear_combination 2*v*hj + v^2*hε
  have e₂ : (j+ε*v)^3 = j^3 := by
    rw [pow_succ,e₁]
    linear_combination j*v*hj
  have e₃ : (f+ε*w)^2 = f^2 := by linear_combination 2*w*hf + w^2*hε
  have e₄ : (j+ε*v)*(f+ε*w) = j*f := by linear_combination w*hj + v*hf + v*w*hε
  unfold disc
  rw [e₁,e₂,e₃,mul_assoc (18*b),e₄]
  ring

def shift (c : R × R) (ε : R) (v : R × R) := (c.1+ε*v.1,c.2+ε*v.2)

theorem variation {c : R × R} {m t x ε : R} (hε : ε^2 = 0)
    (hj : ε*jet c (-m,1) (linePoint m t x) = 0)
    (hf : ε*cubic c (linePoint m t x) = 0) (v : R × R) (s : R) :
    lineDisc (shift c ε v) m (t+ε*s) = lineDisc c m t +
      ε*(-4*(3*x-m^2)^3*(x*v.1+v.2-2*(m*x+t)*s)) := by
  have e₁ : jet (shift c ε v) (-m,1) (linePoint m (t+ε*s) x) =
      jet c (-m,1) (linePoint m t x) + ε*(v.1-2*m*s) := by
    simp only [jet,linePoint,shift]; ring
  have e₂ : cubic (shift c ε v) (linePoint m (t+ε*s) x) =
      cubic c (linePoint m t x) + ε*(x*v.1+v.2-2*(m*x+t)*s) := by
    simp only [cubic,linePoint,shift]; linear_combination -s^2*hε
  rw [translated _ _ _ x,translated c m t x,e₁,e₂,disc_delta hε hj hf]

variable {p k : ℕ} [Fact p.Prime]
variable {c : Level p k × Level p k} {m t : Level p k} {P : ZMod p × ZMod p}

def multiplier (m x : R) := -4*(3*x-m^2)^3

theorem weight_unit (hp : 5 ≤ p) {P d : ZMod p × ZMod p} {m : ZMod p}
    (ho : ordinary d (-m,1) P) : multiplier m P.1 ≠ 0 := by
  have h : 3*P.1-m^2 ≠ 0 := by simpa [bend] using ho.2
  have h4 : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p) = 2^2 by ring]; exact pow_ne_zero _ (two_ne hp)
  exact mul_ne_zero (neg_ne_zero.mpr h4) (pow_ne_zero _ h)

theorem digit_variation
    (ho : ordinary (pairMap (reduce p k) c) (-(reduce p k m),1) P)
    (ht : reduce p k t = phase (-(reduce p k m),1) P)
    (v : Level p k × Level p k) :
    lineDisc (shift c (stride p k) v) m t = lineDisc c m t +
      stride p k * (multiplier m (P.1.val : Level p k) * (P.1.val*v.1+v.2)) := by
  let x : Level p k := P.1.val
  have he : pairMap (reduce p k) (linePoint m t x) = P := by
    ext <;> simp [pairMap,linePoint,x,ht,phase]
  have hj : stride p k*jet c (-m,1) (linePoint m t x) = 0 := by
    apply stride_kills
    rw [map_jet,he,show pairMap (reduce p k) (-m,1) = (-(reduce p k m),1) by simp [pairMap]]
    exact ho.1.2
  have hf : stride p k*cubic c (linePoint m t x) = 0 := by
    apply stride_kills
    rw [map_cubic,he]; exact ho.1.1
  have hε : stride p k^2 = 0 := by rw [sq]; exact stride_kills p k (reduce_stride p k)
  simpa only [mul_zero,add_zero,sub_zero,multiplier,x] using variation hε hj hf v 0

end CubicLifts
