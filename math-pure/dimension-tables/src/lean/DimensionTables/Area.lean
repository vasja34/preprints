module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace DimensionTables

/-- Remaining integral of a marginal capped by d and p/t on [t,1]. -/
def reserve (d p t : ℝ) :=
  d * (max (p/d) t - t) - p * Real.log (max (p/d) t)

theorem reserve_start {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) :
    reserve d p 0 = p - p * Real.log (p/d) := by
  rw [reserve, max_eq_left (div_nonneg hp hd.le), sub_zero, mul_div_cancel₀ _ hd.ne']

theorem reserve_end {d p : ℝ} (hd : 0 < d) (h : p ≤ d) : reserve d p 1 = 0 := by
  simp [reserve, max_eq_right ((div_le_one hd).mpr h)]

/-- The only logarithmic estimate needed on a closed interval away from zero. -/
theorem rectangle_log {x y p c : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hp : 0 ≤ p) (hcy : c*y ≤ p) :
    (y-x)*c ≤ p*(Real.log y - Real.log x) := by
  have hy := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h1 : (y-x)*c ≤ p * (1-x/y) := by
    apply (mul_le_mul_iff_left₀ hy).mp
    have eq : p * (1-x/y)*y = p*(y-x) := by field_simp
    rw [eq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hcy (sub_nonneg.mpr hxy)).trans_eq (mul_comm _ _)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hp)

theorem reserve_step {d p t u c : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (ht : 0 ≤ t) (htu : t ≤ u) (hc : 0 ≤ c) (hcd : c ≤ d) (hcu : u*c ≤ p) :
    (u-t)*c + reserve d p u ≤ reserve d p t := by
  rcases hp.eq_or_lt with he | hp'
  · subst p
    simp only [reserve, zero_div, max_eq_right ht, max_eq_right (ht.trans htu),
      sub_self, mul_zero, zero_mul, add_zero]
    nlinarith
  set x := max (p/d) t
  set y := max (p/d) u
  have hx : 0 < x := (div_pos hp' hd).trans_le (le_max_left _ _)
  have hxy : x ≤ y := max_le_max le_rfl htu
  have hdiff : 0 ≤ (u-t)-(y-x) := by
    dsimp [x,y]
    rcases le_total u (p/d) with h | h
    · rw [max_eq_left h, max_eq_left (htu.trans h)]
      linarith
    · rw [max_eq_right h]
      linarith [le_max_right (p/d) t]
  have hcy : c*y ≤ p := by
    rcases le_total (p/d) u with h | h
    · rw [show y = u from max_eq_right h, mul_comm]; exact hcu
    · rw [show y = p/d from max_eq_left h]
      exact (mul_le_mul_of_nonneg_right hcd (div_nonneg hp hd.le)).trans_eq
        (mul_div_cancel₀ _ hd.ne')
  change (u-t)*c + (d*(y-u) - p*Real.log y) ≤ d*(x-t)-p*Real.log x
  nlinarith [rectangle_log hx hxy hp hcy, mul_le_mul_of_nonneg_left hcd hdiff]

def transfer (b : ℝ) := b + (1-b)*Real.log (1-b)

theorem residual_fraction {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) :
    1-reserve d p 0/d = transfer (1-p/d) := by
  rw [reserve_start hd hp, transfer, sub_sub_cancel]
  ring

theorem worst_loss {x : ℝ} (hx : 0 ≤ x) :
    -(x * Real.log x) ≤ Real.exp (-1) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using (Real.exp_pos (-1)).le
  have k := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) h)
  rw [Real.log_div (Real.exp_pos _).ne' h.ne', Real.log_exp] at k
  have j := mul_le_mul_of_nonneg_right k hx
  rw [sub_mul (Real.exp (-1) / x) 1 x, div_mul_cancel₀ _ h.ne'] at j
  linarith

theorem loss_equality :
    - (Real.exp (-1) * Real.log (Real.exp (-1))) = Real.exp (-1) := by
  rw [Real.log_exp]
  ring

end DimensionTables
