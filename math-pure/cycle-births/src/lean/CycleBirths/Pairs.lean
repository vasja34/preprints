module

public import CycleBirths.Matching

@[expose] public section
noncomputable section
namespace CycleBirths

/-- Flow from the second short bar to the long bar is x-t.
The other short bar sends t. The remaining flow uses the empty bar. -/
def square (a b x u v t : ℝ) : ℝ :=
  u * (|a-(x-t)| + |x-t|) + v * (|b-t| + |t|)

def price (a b x u v : ℝ) : ℝ :=
  u*a + v*b + 2 * min u v * max (-x) 0

theorem short_cost (a t : ℝ) : a + 2 * max (-t) 0 ≤ |a-t| + |t| := by
  rcases le_total (-t) 0 with h|h
  · rw [max_eq_right h]
    linarith [le_abs_self (a-t), le_abs_self t]
  · rw [max_eq_left h]
    linarith [le_abs_self (a-t), neg_le_abs t]

theorem square_lower (a b x u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    price a b x u v ≤ square a b x u v t := by
  have h : max (-x) 0 ≤ max (-(x-t)) 0 + max (-t) 0 :=
    max_le (by linarith [le_max_left (-(x-t)) (0:ℝ), le_max_left (-t) (0:ℝ)])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have m := mul_le_mul_of_nonneg_left h (le_min hu hv)
  have l := mul_le_mul_of_nonneg_right (min_le_left u v) (le_max_right (-(x-t)) (0:ℝ))
  have r := mul_le_mul_of_nonneg_right (min_le_right u v) (le_max_right (-t) (0:ℝ))
  unfold price square
  linarith [mul_le_mul_of_nonneg_left (short_cost a (x-t)) hu,
    mul_le_mul_of_nonneg_left (short_cost b t) hv]

theorem forward_flow (a b x u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (joint : x ≤ a+b) :
    square a b x u v (max (x-a) 0) = price a b x u v := by
  let t := max (x-a) 0
  have h₁ : 0 ≤ t := le_max_right _ _
  have h₂ : t ≤ b := max_le (by linarith) hb
  have h₃ : t ≤ x := max_le (by linarith) hx
  have h₄ : x - t ≤ a := by linarith [show x-a ≤ t from le_max_left _ _]
  change square a b x u v t = _
  unfold square price
  rw [abs_of_nonneg (sub_nonneg.mpr h₄), abs_of_nonneg (sub_nonneg.mpr h₃),
    abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg h₁,
    max_eq_right (neg_nonpos.mpr hx)]
  ring

theorem square_minimum (a b x u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (joint : x ≤ a+b) :
    IsLeast (Set.range (square a b x u v)) (price a b x u v) := by
  constructor
  · rcases le_total 0 x with hx|hx
    · exact ⟨_, forward_flow a b x u v ha hb hx joint⟩
    rcases le_total u v with h|h
    · refine ⟨0, ?_⟩
      unfold square price
      rw [sub_zero, sub_zero, abs_zero, abs_of_nonneg hb,
        abs_of_nonneg (by linarith : 0 ≤ a-x), abs_of_nonpos hx, min_eq_left h,
        max_eq_left (neg_nonneg.mpr hx)]
      ring
    · refine ⟨x, ?_⟩
      unfold square price
      rw [sub_self, sub_zero, abs_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith : 0 ≤ b-x), abs_of_nonpos hx, min_eq_right h,
        max_eq_left (neg_nonneg.mpr hx)]
      ring
  · rintro _ ⟨t,rfl⟩
    exact square_lower _ _ _ _ _ _ hu hv

theorem cover_difference (a b c d e : ℝ) :
    (a+b) + (c+d) - (a+d-e) = b+c+e := by ring

theorem pure_exchange (u v z : ℝ) (hz : 0 ≤ z) :
    price 0 0 (-z) u v = 2 * min u v * z := by
  simp [price, max_eq_left hz]

end CycleBirths
