module

public import OneTail.Grid
public import OneTail.Bins

@[expose] public section
noncomputable section
namespace OneTail

/-- Cross multiplication for cells in a finite uniform table. -/
theorem lattice_gap (count x y N : ℕ) (d : count*N ≠ x*y) :
    count*N+1 ≤ x*y ∨ x*y+1 ≤ count*N := by omega

theorem total_variation (a b c d h : ℝ)
    (p : h ≤ |a|) (q : h ≤ |b|) (r : h ≤ |c|) (s : h ≤ |d|) :
    2*h ≤ (|a|+|b|+|c|+|d|)/2 := by linarith

theorem entropy_floor (tv info h : ℝ) (hv : 2*h ≤ tv) (pos : 0 ≤ h)
    (pinsker : 2*tv^2 ≤ info) : 8*h^2 ≤ info := by
  have w : (2*h)^2 ≤ tv^2 := pow_le_pow_left₀ (by linarith) hv 2
  linarith

/-- s and r are already the two square roots. -/
theorem plan (s r t c : ℝ) (gap : r < s)
    (chosen : (2+r*c)/(s-r) ≤ t) : r*(t+c) ≤ s*t-2 := by
  have h := (div_le_iff₀ (sub_pos.mpr gap)).mp chosen
  linarith

/-- Numerical separation after the analytic density comparison. -/
theorem factor_three (b e d m p : ℝ) (hb : 2 ≤ b) (he : 4 < e)
    (hd : 0 < d) (small : d ≤ 8/3) (pos : 0 < p)
    (density : b*e/d ≤ m/p) : 3*p < m := by
  have q : 3 < b*e/d := by
    rw [lt_div_iff₀ hd]
    nlinarith
  exact (lt_div_iff₀ pos).mp (q.trans_le density)

/-- An observation with strict error smaller than the independent reading. -/
theorem margin (m p obs : ℝ) (err : |obs-m| < p)
    (cases : m = p ∨ 3*p < m) : (obs < 2*p ↔ m=p) ∧ (2*p < obs ↔ 3*p < m) := by
  rw [abs_lt] at err
  rcases cases with h|h <;> constructor <;> constructor <;> intro <;> linarith

theorem inverse (q u t s D : ℝ) (p : 0 < t) (n : 0 ≤ q)
    (cap : q ≤ u*t) (sq : u^2 = s-D) : D ≤ s-(q/t)^2 := by
  have h := (div_le_iff₀ p).mpr cap
  linarith [pow_le_pow_left₀ (div_nonneg n p.le) h 2]

end OneTail
