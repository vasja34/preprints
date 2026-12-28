module

public import CycleBirths.Signs

@[expose] public section
noncomputable section
namespace CycleBirths

/-- Length on a sector in which the hidden orientation uses exponent h-x. -/
def response (k h x τ : ℝ) : ℝ :=
  k*(1-τ) + τ * max (k-h+x) 0

theorem signal_step (k h : ℕ) (τ : ℝ) :
    response k h 1 τ - response k h 0 τ = if h ≤ k then τ else 0 := by
  unfold response
  split_ifs with hle
  · have hl : (h:ℝ) ≤ k := by exact_mod_cast hle
    rw [max_eq_left (by linarith : (0:ℝ) ≤ k-h+1),
      max_eq_left (by linarith : (0:ℝ) ≤ k-h+0)]
    ring
  · have hl : (k:ℝ) + 1 ≤ h := by exact_mod_cast Nat.lt_of_not_ge hle
    rw [max_eq_right (by linarith : (k:ℝ)-h+1 ≤ 0),
      max_eq_right (by linarith : (k:ℝ)-h+0 ≤ 0)]
    ring

def isolated (k h : ℕ) (τ : ℝ) :=
  response k h 1 τ - response k h 0 τ -
   (response k (h+1:ℕ) 1 τ - response k (h+1:ℕ) 0 τ)

theorem isolate_depth (k h : ℕ) (τ : ℝ) :
    isolated k h τ = if k = h then τ else 0 := by
  unfold isolated
  rw [signal_step, signal_step]
  split_ifs <;> first | ring1 | omega

theorem decision_separation {a b x t : ℝ} (ht : 0 < t) (gap : t ≤ |a-b|)
    (ha : |x-a| ≤ t/3) : t/3 < |x-b| := by
  have m := abs_sub_le a x b
  rw [abs_sub_comm a x] at m
  linarith

theorem diagonal_cancellation (c a d e z : ℝ) :
    rankFormula c a (d+z) (e+z) = rankFormula c a d e := by
  unfold rankFormula
  ring

theorem information_per_flip (u v t : ℝ) (lo : 1/4 ≤ v) (hi : v ≤ 1/2)
    (gap : |u-v| ≤ t) : (u-v)^2/(v*(1-v)) ≤ 16/3*t^2 := by
  have h : 3/16 ≤ v*(1-v) := by
    nlinarith [mul_nonneg (show 0 ≤ v-1/4 by linarith) (show 0 ≤ 3/4-v by linarith)]
  have e : (u-v)^2 ≤ t^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u-v)) gap 2
  apply (div_le_iff₀ (by linarith : 0 < v*(1-v))).mpr
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem adaptive_factor {δ entropy total : ℝ} (hd : δ ≤ 1/4) (he : 0 ≤ entropy)
    (hlog : total ≤ entropy/2) :
    entropy/4 ≤ (1-δ)*entropy - total := by nlinarith

theorem subdivision_counts (m s h b : ℝ) :
    h * (m+s) - (b+h*s) = h*m-b := by ring

end CycleBirths
