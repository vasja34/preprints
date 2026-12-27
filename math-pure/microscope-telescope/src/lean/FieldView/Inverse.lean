module

public import FieldView.Junction
public import Mathlib.Tactic.Push

@[expose] public section

/-! Return from the compressed responses with one calibration.
The quantile grid has a known list length. Entries are counted with repetitions. -/
namespace FieldView
noncomputable section
open Finset

theorem decode_map {T r K : ℝ} (e : T = r*K) (h : K ≠ 0) : T/K = r := by
  rw [e,mul_div_cancel_right₀ _ h]

theorem decode_law {T r K : ℝ} (e : T = r*K) (h : r ≠ 0) : T/r = K := by
  rw [e,mul_div_cancel_left₀ _ h]

theorem no_probe (K L : ℝ) : 0*K = 0*L := by simp

theorem rectangle {a b c d r s K L : ℝ} (ax : a = r*K) (bx : b = r*L)
    (cx : c = s*K) (dx : d = s*L) : a*d = b*c := by
  rw [ax,bx,cx,dx]
  ring

theorem fourth {a b c d : ℝ} (eq : a*d = b*c) (ha : a ≠ 0) : d = b*c/a := by
  rw [← eq,mul_div_cancel_left₀ _ ha]

theorem translation {n : ℕ} (z p : ℕ → ℝ) (hp : Tail n p 1) (b : ℝ)
    {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    centered n (fun i => z i + b) p a = centered n z p a := by
  rw [centered_gaps _ hp ha hb, centered_gaps _ hp ha hb]
  refine sum_congr rfl fun i _ => ?_
  unfold gaps
  ring

theorem doubled_score {n : ℕ} (z p : ℕ → ℝ) (a : ℝ) :
    centered n (fun i => 2*z i) p a = 2 * centered n z p a := by
  unfold centered moment
  rw [mul_sub,mul_sum,mul_sum]
  congr 1 <;> exact sum_congr rfl fun i _ => by ring

def grid (n i : ℕ) := (i:ℝ)/(n:ℝ)

theorem grid_step {n : ℕ} (hn : 0 < n) (i : ℕ) :
    jump (grid n) i = 1/(n:ℝ) := by
  have h : (n:ℝ) ≠ 0 := by positivity
  unfold jump grid
  push_cast
  field_simp
  ring

theorem grid_le {n i j : ℕ} (h : i ≤ j) : grid n i ≤ grid n j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem grid_tail {n : ℕ} (h : 0 < n) : Tail n (grid n) 1 := by
  refine ⟨by simp [grid],div_self (ne_of_gt (by positivity)),?_⟩
  intro i _
  rw [grid_step h]
  positivity

theorem clipped_step {n : ℕ} (hn : 0 < n) (k i : ℕ) :
    jump (fun j => min (grid n j) (grid n k)) i =
      if i < k then 1/(n:ℝ) else 0 := by
  split
  next hi =>
    dsimp only [jump]
    rw [min_eq_left (grid_le (show i+1 ≤ k from hi)),min_eq_left (grid_le hi.le)]
    exact grid_step hn i
  next hi =>
    have le := Nat.le_of_not_gt hi
    dsimp only [jump]
    rw [min_eq_right (grid_le (show k ≤ i+1 from Nat.le_succ_of_le le)),min_eq_right (grid_le le),sub_self]

theorem order_step {n : ℕ} (z : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    moment n z (fun j => min (grid n j) (grid n (i+1))) -
      moment n z (fun j => min (grid n j) (grid n i)) = z i * (1/(n:ℝ)) := by
  have hn := Nat.zero_lt_of_lt hi
  unfold moment
  rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [clipped_step hn,clipped_step hn, ite_eq_left (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _)]
    ring
  · intro j _ hji
    rw [clipped_step hn,clipped_step hn]
    rcases lt_or_gt_of_ne hji with h|h
    · rw [ite_eq_left (Nat.lt_succ_of_lt h),ite_eq_left h,sub_self]
    · rw [ite_eq_right (not_lt.mpr h),ite_eq_right (not_lt.mpr h.le),sub_self]

theorem scale_moment (n : ℕ) (z p : ℕ → ℝ) (a : ℝ) :
    moment n z (fun i => a*p i) = a * moment n z p := by
  unfold moment jump
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem grid_inverse {n : ℕ} (z : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    (n:ℝ) * (centered n z (grid n) (grid n (i+1)) -
      centered n z (grid n) (grid n i)) = z i - moment n z (grid n) := by
  have hn := Nat.zero_lt_of_lt hi
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have eq := order_step z hi
  have st := grid_step hn i
  unfold jump at st
  unfold centered
  rw [scale_moment n z (grid n) (grid n (i+1)),scale_moment n z (grid n) (grid n i)]
  have first := sub_eq_iff_eq_add.mp eq
  rw [first, sub_eq_iff_eq_add.mp st]
  field_simp
  ring

theorem inverse_error {N l r x y e : ℝ} (h : 0 ≤ N)
    (hl : |l-x| ≤ e) (hr : |r-y| ≤ e) :
    |N*(r-l)-N*(y-x)| ≤ 2*N*e := by
  rw [← mul_sub,abs_mul,abs_of_nonneg h]
  have a : |(r-l)-(y-x)| ≤ 2*e := by
    obtain ⟨_,_⟩ := abs_le.mp hl
    obtain ⟨_,_⟩ := abs_le.mp hr
    apply abs_le.mpr
    constructor <;> linarith
  linarith [mul_le_mul_of_nonneg_left a h]

end
end FieldView
