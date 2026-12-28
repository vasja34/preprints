module

public import Survival.Ranks

@[expose] public section
noncomputable section
namespace Survival

/-- Weight left after meeting a row of demand 1-t on a column of mass one. -/
def remainder (mass forced : ℝ) := mass - forced

theorem forced_entry (t : ℝ) : remainder 1 (1-t) = t := by
  unfold remainder
  ring

theorem price_under_forcing {ι : Type*} (s : Finset ι) (w cost : ι → ℝ)
    {t H : ℝ} (nonneg : ∀ i ∈ s, 0 ≤ w i) (ceiling : ∀ i ∈ s, cost i ≤ H)
    (charge : (1-t) + ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * cost i ≤ t*H := by
  have h : ∑ i ∈ s, w i = t := by linarith
  calc
    _ ≤ ∑ i ∈ s, w i * H := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (ceiling i hi) (nonneg i hi)
    _ = t*H := by rw [← Finset.sum_mul,h]

theorem residual_frequency (w s : ℝ) (h : s < 1) :
    (1-s)*(w/(1-s)) = w := by
  have nz : 1-s ≠ 0 := by linarith
  field_simp

theorem outer_split {w s t : ℝ} (h : s < 1) :
    (1-s)*(w/(1-s)*t) = w*t := by rw [← mul_assoc,residual_frequency w s h]

theorem active_output (q slope z : ℤ) :
    q*slope*z+(q-slope)*(q*z) = q*q*z := by ring

theorem default_output (q s z : ℤ) :
    q*s*z+(q-s)*0 = q*s*z := by ring

theorem unit_gains (a b : ℝ) : (1-b)+(1-a)+(a+b)+0 = 2 := by ring

theorem cost_of_pair (w t h d : ℝ) :
    (w*(h+d)+w*t*h)+(w*(h+d)+w*(1-t)*h) = w*(3*h+2*d) := by ring

theorem cost_increase (w h d : ℝ) :
    w*(3*h+2*d)-w*(3*h+d) = w*d := by ring

theorem two_small_weights {a b w t H : ℝ}
    (ht : 0 ≤ t) (u : t ≤ 1) (lo : a ≤ w) (hi : b ≤ w)
    (nonneg : 0 ≤ H) : (a*t+b*(1-t))*H ≤ w*H := by
  apply mul_le_mul_of_nonneg_right _ nonneg
  nlinarith [mul_le_mul_of_nonneg_right lo ht,
     mul_le_mul_of_nonneg_right hi (show 0 ≤ 1-t by linarith)]

theorem sum_of_public_costs {prefixCost direct bound : ℝ} (pos : 0 ≤ prefixCost)
    (price : prefixCost+direct ≤ bound) : direct ≤ bound := by linarith

theorem rank_outside_bands {both overlap band : ℝ} (same : both+overlap = 2+2)
    (shared : 2*(1-band) ≤ overlap) :
    both-overlap ≤ 4*band := by linarith

theorem root_reserve {x y w t : ℝ} (small : x+y ≤ w+t) (h : 0 ≤ y) :
    1-(w+t) ≤ 1-x := by linarith


end Survival
