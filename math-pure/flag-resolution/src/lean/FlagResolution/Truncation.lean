module

public import FlagResolution.PairPhase

/-! # Reduction to shorter observations outside the radius -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Scores
variable {m : ℕ} {r : ℝ}

def error (m : ℕ) (r a b c : ℝ) :=
    response m r (.T a b c) - clipped (ramp r) (.T a b c)

theorem swap (m : ℕ) (r a b c : ℝ) : error m r a b c = error m r b a c := by
  simp only [error,response,value,clipped]
  simp_rw [fun u : Space m => add_comm ((train r u).frac a) ((train r u).frac b),
    add_comm (ramp r a) (ramp r b)]

theorem cycle (m : ℕ) (r a b c : ℝ) : error m r a b c = error m r c a b := by
  simp only [error,response,value,clipped]
  simp_rw [fun u : Space m => add_comm ((train r u).frac a + (train r u).frac b)
    ((train r u).frac c),add_comm (ramp r a + ramp r b) (ramp r c),add_assoc]

theorem outside (hr : 0 < r) (hm : 0 < m) {a : ℝ} (ha : r ≤ |a|) (b c : ℝ) :
    error m r a b c = 0 := by
  rw [error,sub_eq_zero,response,clipped]
  rcases le_abs.mp ha with pos | neg
  · have x : max (ramp r a + ramp r b + ramp r c - 2) 0 = 0 := by
      rw [ramp_zero hr pos]
      exact max_eq_right (by linarith [(ramp_bounds r b).2,(ramp_bounds r c).2])
    rw [x]
    apply integral_eq_zero_of_ae
    filter_upwards [good m] with u hu
    change max (frac r a u + frac r b u + frac r c u - 2) 0 = 0
    have w : frac r a u = 0 := upper hr hu hm pos
    exact max_eq_right (by linarith [(frac_unit hm r b u).2,(frac_unit hm r c u).2])
  · have l : a ≤ -r := by linarith
    rw [ramp_one hr l,show 1+ramp r b+ramp r c-2=ramp r b+ramp r c-1 by ring,
      ← mean_pair hr hm]
    apply integral_congr_ae
    filter_upwards [good m] with u hu
    change max (frac r a u + frac r b u + frac r c u - 2) 0 = _
    rw [show frac r a u = 1 from lower hr hu l]
    congr 1
    ring

theorem triple_limit (hm : 0 < m) (r a b c : ℝ) (u : Space m) :
    value r (.T a b c) u ≤ max (frac r a u + frac r b u - 1) 0 := by
  change max (frac r a u + frac r b u + frac r c u - 2) 0 ≤ _
  exact max_le_max (by linarith [(frac_unit hm r c u).2]) le_rfl

end FlagResolution.Phase
