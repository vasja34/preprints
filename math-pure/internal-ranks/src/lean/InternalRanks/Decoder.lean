module

public import InternalRanks.Columns

@[expose] public section
noncomputable section
namespace InternalRanks


theorem list_cost (p u v t x y l : ℝ) (pos : 0 ≤ t)
    (err : p ≤ u+v) (hit : u*t ≤ x) (miss : v*t-l ≤ y) :
    p*t ≤ x+y+l := by
  linarith [mul_le_mul_of_nonneg_right err pos]

theorem union_exponent (q b t : ℝ) (scale : q = b*t^2) (pb : 0 < b) (pt : 0 < t) :
    b*t/q = 1/t := by
  rw [scale]
  field_simp

theorem conditional (a b c n L h d₁ d₂ : ℝ)
    (drop : a = n*h+c-b) (extra : c ≤ n*d₁)
    (gain : n*(h-d₂) ≤ b) (info : b ≤ n*(L+h)) :
    a ≤ n*(d₁+d₂) ∧ 0 ≤ n*(L+h)-b ∧ n*(L+h)-b ≤ n*(L+d₂) := by
  constructor
  · linarith
  constructor <;> linarith

theorem average_loss (p q t x y L l : ℝ) (equal : x+y ≤ 2*L) (small : l ≤ L)
    (forward : p*t ≤ x+2*y+L+l) (back : q*t ≤ y+2*x+L+l) :
    (p+q)/2 * t ≤ 5*L := by linarith

theorem errors (p t m L : ℝ) (lo : 0 ≤ p) (pos : 0 < L) (many : 1 < m)
    (bound : p*t ≤ 5*L) (rate : (m-1)*L ≤ 2*t) :
    p ≤ 10/(m-1) := by
  apply (le_div_iff₀ (by linarith : 0 < m-1)).mpr
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith [mul_le_mul_of_nonneg_left rate lo]

theorem half (m : ℝ) (h : 21 ≤ m) : 10/(m-1) ≤ 1/2 := by
  rw [div_le_iff₀ (by linarith : 0 < m-1)]
  linarith

theorem decoding (u v L a b e : ℝ) (x : L-a ≤ u) (y : L-b ≤ v)
    (cut : (a+b)/2 ≤ e) : 4*(L-e) ≤ 2*(u+v) := by linarith

end InternalRanks
