module

public import HiddenBoxes.Costs

@[expose] public section
noncomputable section
namespace HiddenBoxes


def score (x y z : ℝ) := 1-x*y*z/2048

theorem two_negative {x y z : ℝ} (a : -8 ≤ x) (b : -8 ≤ y)
    (c : z ≤ 16) (d : x ≤ 0) (e : y ≤ 0) (f : 0 ≤ z) :
    1/2 ≤ score x y z := by
  have h := triple (neg_nonneg.mpr d) (neg_nonneg.mpr e) f
    (show -x ≤ 8 by linarith) (show -y ≤ 8 by linarith) c
  unfold score
  linarith

theorem sign_test {x y z : ℝ} (a : -8 ≤ x ∧ x ≤ 16)
    (b : -8 ≤ y ∧ y ≤ 16) (c : -8 ≤ z ∧ z ≤ 16)
    (h : score x y z < 1/2) : 0 < x ∧ 0 < y ∧ 0 < z := by
  have p : 0 < x*y*z := by unfold score at h; linarith
  rcases le_or_gt x 0 with hx|hx <;> rcases le_or_gt y 0 with hy|hy <;>
    rcases le_or_gt z 0 with hz|hz
  · exact False.elim (p.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos hx hy) hz))
  · exact False.elim (h.not_ge (two_negative a.1 b.1 c.2 hx hy hz.le))
  · have k := two_negative a.1 c.1 b.2 hx hz hy.le
    unfold score at k h; linarith
  · exact False.elim (p.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hx hy.le) hz.le))
  · have k := two_negative b.1 c.1 a.2 hy hz hx.le
    unfold score at k h; linarith
  · exact False.elim (p.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hx.le hy) hz.le))
  · exact False.elim (p.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hx.le hy.le) hz))
  exact ⟨hx,hy,hz⟩

theorem diagonal_test {M : Type*} (b : M → ℝ) (hb : ∀ x, -8 ≤ b x ∧ b x ≤ 16) :
    (∀ x y z, 0 ≤ score (b x) (b y) (b z)) ↔ ∀ x, b x ^ 3 ≤ 2048 := by
  constructor
  · intro h x
    have d := h x x x
    unfold score at d
    linarith
  intro h x y z
  by_contra! hn
  obtain ⟨p,q,r⟩ := sign_test (hb x) (hb y) (hb z) (lt_trans hn (by norm_num))
  let m := max (b x) (max (b y) (b z))
  have cx : b x ≤ m := le_max_left _ _
  have cy : b y ≤ m := le_max_of_le_right (le_max_left _ _)
  have cz : b z ≤ m := le_max_of_le_right (le_max_right _ _)
  have cp : m^3 ≤ 2048 := by
    unfold m
    rcases max_choice (b x) (max (b y) (b z)) with e|e
    · rw [e]; exact h x
    rw [e]
    rcases max_choice (b y) (b z) with e|e
    · rw [e]; exact h y
    rw [e]; exact h z
  unfold score at hn
  linarith [triple p.le q.le r.le cx cy cz]

theorem first_bracket {M : Type*} (b : M → ℝ) (hb : ∀ x, -8 ≤ b x ∧ b x ≤ 16)
    (small : ∀ x, b x ≤ 32/3) (x y z : M) : 0 ≤ score (b x) (b y) (b z) := by
  apply (diagonal_test b hb).mpr _ x y z
  intro w
  rcases le_or_gt (b w) 0 with h|h
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (b w)) h]
  have e := pow_le_pow_left₀ h.le (small w) 3
  linarith

theorem second_bracket (b : ℝ) (large : 16-24/50 ≤ b) : score b b b < 0 := by
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16-24/50) large 3
  unfold score
  linarith

/-- If both components have a positive margin, a strip derivative below
that margin cannot spoil nonnegativity of the corrected mixed density. -/
theorem cut_margin (θ r ε d : ℝ) (h : 0 ≤ θ) (k : θ ≤ 1)
    (e : ε ≤ 1) (m : ε ≤ r) (a : |d| ≤ ε) :
    0 ≤ 1-θ + θ*r+d := by
  linarith [(abs_le.mp a).1, mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr e),
    mul_nonneg h (sub_nonneg.mpr m)]

/-- The first-order necessary condition for an asymmetric near violation,
with all product remainder terms exposed. -/
theorem tilt_sum (a b c h e : ℝ)
    (q : 1-e ≤ (1+(h-a))*(1+(h-b))*(1+(h-c)))
    (r : (h-a)*(h-b)+(h-b)*(h-c)+(h-a)*(h-c)+(h-a)*(h-b)*(h-c) ≤ e) :
    a+b+c ≤ 3*h+2*e := by linarith

end HiddenBoxes
