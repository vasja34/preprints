module

public import CycleBirths.Layers

@[expose] public section
noncomputable section
namespace CycleBirths

open Finset

def slope (f : ℕ → ℝ) (i : ℕ) := f (i+1) - f i

def curvature (f : ℕ → ℝ) (i : ℕ) := slope f i - slope f (i+1)

theorem exact_depth (f : ℕ → ℝ) (i : ℕ) :
    curvature f i = 2 * f (i+1) - f i - f (i+2) := by
  unfold curvature slope
  ring

theorem partial_inverse (f : ℕ → ℝ) (k n : ℕ) :
    ∑ i ∈ range n, (min (i+1) k : ℕ) * curvature f i =
      f (min n k) - f 0 - (min n k : ℕ) * slope f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n < k
    · rw [min_eq_left h.le, min_eq_left h]
      unfold curvature slope
      push_cast
      ring
    · have le : k ≤ n := Nat.le_of_not_lt h
      rw [min_eq_right le, min_eq_right (le.trans n.le_succ)]
      unfold curvature
      ring

theorem inverse_finite (f : ℕ → ℝ) (k n : ℕ) (start : f 0 = 0)
    (stopped : f n = 0) (nextZero : f (n+1) = 0) (hk : k ≤ n) :
    ∑ i ∈ range n, (min (i+1) k : ℕ) * curvature f i = f k := by
  rw [partial_inverse, min_eq_right hk]
  simp [start,slope,stopped,nextZero]

theorem first_moment_zero (f : ℕ → ℝ) (n : ℕ) (start : f 0 = 0)
    (stopped : f n = 0) (nextZero : f (n+1) = 0) :
    ∑ i ∈ range n, ((i:ℝ)+1) * curvature f i = 0 := by
  rw [← stopped]
  refine Eq.trans ?_ (inverse_finite f n n start stopped nextZero le_rfl)
  refine sum_congr rfl fun i hi => ?_
  rw [min_eq_left (show i+1 ≤ n from mem_range.mp hi)]
  push_cast
  rfl

theorem common_mass (x y : ℝ) :
    x+y = |y-x| + 2*min x y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

def charge (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, ((i:ℝ)+1)*f i

theorem price_identity (x y f : ℕ → ℝ) (n : ℕ) (start : f 0 = 0)
    (stopped : f n = 0) (nextZero : f (n+1) = 0)
    (realizes : ∀ i < n, y i - x i = curvature f i) :
    charge x n = charge y n ∧
    charge x n = charge (fun i => |curvature f i|) n / 2 +
      charge (fun i => min (x i) (y i)) n := by
  have zero := first_moment_zero f n start stopped nextZero
  have he : charge y n - charge x n = 0 := by
    unfold charge
    rw [← sum_sub_distrib, ← zero]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sub, realizes i (mem_range.mp hi)]
  have h : charge x n + charge y n = charge (fun i => |curvature f i|) n +
      2 * charge (fun i => min (x i) (y i)) n := by
    unfold charge
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_add, common_mass (x i) (y i), realizes i (mem_range.mp hi)]
    ring
  constructor <;> linarith

theorem minimal_split (g : ℝ) :
    max g 0 - max (-g) 0 = g ∧ min (max g 0) (max (-g) 0) = 0 := by
  rcases le_total 0 g with h|h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h),min_eq_right h]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h),min_eq_left (neg_nonneg.mpr h)]

theorem singleton_price (h : ℕ) (positive : 0 < h) :
    ((h-1 : ℕ) : ℝ) + ((h+1 : ℕ) : ℝ) = 2*h := by
  rw [Nat.cast_sub positive, Nat.cast_add]
  push_cast
  ring

end CycleBirths
