module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DensityBarriers

/-- Lower sector-screening inequality from a lower bound `P ≤ p`. -/
theorem floor_edge (u v p q P : ℤ) (left : P ≤ p) (pos : 0 ≤ P)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * (P * P) - v * (p * q) ≤ P * (u * p - v * q) := by
  have e := mul_nonneg (sub_nonneg.mpr left) (add_nonneg (mul_nonneg hu pos) (mul_nonneg hv hq))
  nlinarith only [e]

/-- Upper sector-screening inequality from an upper bound `p ≤ R`. -/
theorem upper_edge (u v p q R : ℤ) (right : p ≤ R) (pos : 0 ≤ R)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v * (p * q) - u * (R * R) ≤ R * (v * q - u * p) := by
  have e := mul_nonneg (sub_nonneg.mpr right) (add_nonneg (mul_nonneg hu pos) (mul_nonneg hv hq))
  nlinarith only [e]

/-- Two-sided sector screen: `(u*p - v*q)^2 ≤ c^2` bounds `v*(p*q)` from both edges of `[P, R]`. -/
theorem screen_both (u v p q P R c : ℤ) (left : P ≤ p) (right : p ≤ R) (pos : 0 ≤ P)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) (sq : (u * p - v * q) ^ 2 ≤ c ^ 2) :
    u * (P * P) ≤ v * (p * q) + P * c ∧ v * (p * q) ≤ u * (R * R) + R * c := by
  have a : u * p - v * q ≤ c := by nlinarith only [hc, sq]
  have b : v * q - u * p ≤ c := by nlinarith only [hc, sq]
  have pr : 0 ≤ R := pos.trans (left.trans right)
  have x := (floor_edge u v p q P left pos hq hu hv).trans (mul_le_mul_of_nonneg_left a pos)
  have y := (upper_edge u v p q R right pr hq hu hv).trans (mul_le_mul_of_nonneg_left b pr)
  omega

/-- Monotonicity exclusion: failing the floor screen at `(u, v)` excludes all steeper ratios `(f, g)` with `u ≤ f` and `g ≤ v`. -/
theorem closest (u v f g p q P c : ℤ) (ord : p ≤ q)
    (small : 0 ≤ p) (hf : u ≤ f) (hg : g ≤ v)
    (pos : 0 < P) (ob : u * (P * P) > v * (p * q) + P * c)
    (left : P ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    c < f * p - g * q := by
  have hq := small.trans ord
  have z := floor_edge u v p q P left (le_of_lt pos) hq hu hv
  have e : c < u * p - v * q := lt_of_mul_lt_mul_left (by omega : P * c < P * (u * p - v * q)) (le_of_lt pos)
  have x := mul_le_mul_of_nonneg_right hf small
  have y := mul_le_mul_of_nonneg_right hg hq
  omega

/-- Rearrangement orientation: for `p ≤ q` and `v ≤ u`, `u*p + v*q ≤ v*p + u*q`. -/
theorem reverse (p q u v : ℤ) (ord : p ≤ q) (s : v ≤ u) :
    u * p + v * q ≤ v * p + u * q := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr s)]

/-- Band tolerance bound: `t^2 + n = (h + j)^2` with `h^2 ≤ n`, `2*h ≤ U`, `j ≤ k`, `k*(U + k) ≤ c^2` gives `t ≤ c`. -/
theorem band (h j k U t n c : ℕ) (sq : h * h ≤ n) (eq : t * t + n = (h + j) * (h + j))
    (hh : 2 * h ≤ U) (hj : j ≤ k) (cap : k * (U + k) ≤ c * c) :
    t ≤ c := by
  have q := Nat.mul_le_mul hj (show 2 * h + j ≤ U + k by omega)
  by_contra! r
  nlinarith only [sq, eq, q, cap, Nat.mul_self_lt_mul_self r]

end DensityBarriers
