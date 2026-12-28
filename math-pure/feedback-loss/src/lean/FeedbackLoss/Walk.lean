module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace FeedbackLoss

theorem two_branches (g : ℝ → ℝ) (c x y : ℝ) (inc : StrictMono g)
    (step : ∀ v, g (v+2*c) = g v + 2*c) (pos : 0 < c) (link : g x = y) :
    g (x-c) < y ∧ y < g (x+c) ∧ g (x-c)+c = g (x+c)-c := by
  have h := step (x-c)
  rw [show x-c+2*c = x+c by ring] at h
  subst y
  exact ⟨inc (by linarith), inc (by linarith), by linarith⟩

theorem balanced_edges (f e : ℝ → ℝ) (c : ℝ)
    (balance : ∀ x, e x + e (x-c) = f x) (x : ℝ) :
    e (x-c) + (f (x+c) - e (x+c)) = f x := by
  have b := balance (x+c)
  rw [add_sub_cancel_right] at b
  linarith [balance x]

theorem both_edges (f e : ℝ → ℝ) (c : ℝ)
    (balance : ∀ x, e x + e (x-c) = f x)
    (pos : ∀ x, 0 < e x) (x : ℝ) :
    0 < e x / f x ∧ e x / f x < 1 := by
  have h : 0 < f x := by linarith [balance x, pos x, pos (x-c)]
  exact ⟨div_pos (pos x) h, (div_lt_one h).mpr (by linarith [balance x, pos (x-c)])⟩

theorem flow_period (f e : ℝ → ℝ) (c : ℝ)
    (stationary : ∀ x, f x = e (x-c) + (f (x+c)-e (x+c))) (x : ℝ) :
    e x + e (x-c) - f x = e (x+c) + e x - f (x+c) := by
  linarith [stationary x]

theorem dual_step (A B : ℝ → ℝ) (x y c s : ℝ)
    (fenchel : x*(y-c*s) ≤ A x + B (y-c*s))
    (periodic : (y-c*s)^2 - 2*B (y-c*s) = (y+c)^2 - 2*B (y+c)) :
    x^2 - 2*A x + ((y+c)^2 - 2*B (y+c)) ≤ (x - (y-c*s))^2 := by
  linarith

theorem branch_cost (y p c : ℝ) (small : |p-y| < c) :
    (|y-(p+c)|-c)^2 = (p-y)^2 ∧ (|y-(p-c)|-c)^2 = (p-y)^2 := by
  obtain ⟨l,h⟩ := abs_lt.mp small
  rw [abs_of_neg (by linarith : y-(p+c)<0), abs_of_pos (by linarith : 0<y-(p-c))]
  constructor <;> ring

theorem monotone_step (p q a b x y : ℝ) (lt : p < q)
    (left : a - 2*p*x + p^2 ≤ b - 2*p*y + p^2)
    (right : b - 2*q*y + q^2 ≤ a - 2*q*x + q^2) : x ≤ y := by
  by_contra! h
  linarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr h)]

theorem squeeze_cost (C D c d L : ℝ)
    (value : 2*L = C + 2*c*d - c^2) (test : D ≤ 2*L - 2*d*d + d^2) :
    D ≤ 2*L - d^2 ∧ 2*L - d^2 = C - (c-d)^2 ∧ 2*L - d^2 ≤ C := by
  refine ⟨by linarith, by linarith, by linarith [sq_nonneg (c-d)]⟩

theorem no_mixing (a b c : ℝ) (ha : a < c) (hb : c < b)
    (p : ℝ) (pos : 0 < p) (proper : p < 1) :
    |p*a + (1-p)*b - c| < p*|a-c| + (1-p)*|b-c| := by
  rw [abs_of_neg (sub_neg.mpr ha), abs_of_pos (sub_pos.mpr hb)]
  exact abs_lt.mpr ⟨by linarith [mul_pos (sub_pos.mpr proper) (sub_pos.mpr hb)],
    by linarith [mul_pos pos (sub_pos.mpr ha)]⟩

end FeedbackLoss
