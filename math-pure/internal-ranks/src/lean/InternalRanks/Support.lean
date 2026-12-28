module

public import InternalRanks.Columns

@[expose] public section
noncomputable section
namespace InternalRanks


def payoff (a penalty x y s : ℝ) := y+(penalty-a)*x-penalty*s

theorem tension (a penalty x y s i : ℝ) :
    payoff a penalty x y s =
      (1-a)*i - ((1-a)*(i-x-y+s)+a*(s-y)+(penalty-1)*(s-x)) := by
  unfold payoff
  ring

theorem tensor {ι : Type*} (t : Finset ι)
    (x y s : ι → ℝ) (a penalty u v r : ℝ)
    (p : a ≤ penalty) (left : u ≤ ∑ i ∈ t, x i)
    (right : v ≤ ∑ i ∈ t, y i) (joint : r = ∑ i ∈ t, s i) :
    payoff a penalty u v r ≤ ∑ i ∈ t, payoff a penalty (x i) (y i) (s i) := by
  simp only [payoff, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [joint]
  linarith [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr p)]

theorem continuity (a penalty x y s u v r hx hy : ℝ)
    (pos : 0 ≤ penalty) (order : a ≤ penalty)
    (l : u ≤ x+hx) (m : v ≤ y+hy) (n : s ≤ r) :
    payoff a penalty u v r - payoff a penalty x y s ≤ hy+(penalty-a)*hx := by
  unfold payoff
  linarith [mul_le_mul_of_nonneg_left n pos, mul_le_mul_of_nonneg_left l (sub_nonneg.mpr order)]

theorem both (a penalty g x y : ℝ) (pos : a < 1+penalty)
    (left : |g| ≤ y+(penalty-a)*x) (right : |g| ≤ x+(penalty-a)*y) :
    4*|g|/(1+penalty-a) ≤ 2*(x+y) := by
  rw [div_le_iff₀ (sub_pos.mpr pos)]
  linarith

theorem nonpositive (a penalty x y s : ℝ)
    (bound : (penalty-a)*x+y ≤ penalty*s) :
    payoff a penalty x y s ≤ 0 := by unfold payoff; linarith

theorem reverse_gap (a h l : ℝ) :
    payoff a 9 (h+l) h (h+l) = (1-a)*h-a*l := by
  unfold payoff
  ring

theorem small_exponents :
    9/(9-4/7:ℝ) = 63/59 ∧ (9/8:ℝ) - 63/59 = 27/472 ∧
    (1/2:ℝ)*((9/8-1)/(63/59-1)) = 59/64 := by norm_num

theorem exact_integer : (59:ℕ)^472*4^27 < 64^472 := by
  rw [show (472 : ℕ) = 236*2 by decide, pow_mul, pow_mul]
  decide

end InternalRanks
