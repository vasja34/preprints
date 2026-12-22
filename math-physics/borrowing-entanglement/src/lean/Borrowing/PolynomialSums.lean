module

public import Borrowing.PolynomialHeight

@[expose] public section

/-! Cancellation by a recurrence, with no divisions by a branch probability. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m k : ℕ} {L x : ℝ}

def linearShift (k : ℕ) (L x : ℝ) := curve k L * (2*x-L)

def shiftedSum (k : ℕ) (L x : ℝ) (p : Spectrum m) (s j : ℕ) :=
  ∑ i, p i * (-log (p i))^j * height k L (x - -log (p i))^s

def polyBound (m : ℕ) : ℕ → ℕ → ℝ
  | 0,j => (m:ℝ) * j.factorial
  | s+1,j => polyBound m s j + polyBound m s (j+1) + polyBound m s (j+2)

theorem poly_nonneg (m s j : ℕ) : 0 ≤ polyBound m s j := by
  induction s generalizing j with
  | zero => rw [polyBound]; positivity
  | succ s ih => rw [polyBound]; exact add_nonneg (add_nonneg (ih _) (ih _)) (ih _)

theorem linear_bound (k : ℕ) [NeZero k] (hx : 0 ≤ x) (hx' : x ≤ L) :
    |linearShift k L x| ≤ 1 := by
  have hc := curve_pos k (hx.trans hx')
  rw [linearShift,abs_mul,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left (show |2*x-L| ≤ 1+L by
    rw [abs_le]; constructor <;> linarith) hc.le).trans (curve_shallow k (hx.trans hx'))

theorem quadratic_shift (k : ℕ) (L x u : ℝ) :
    height k L (x-u) = height k L x + linearShift k L x * u - curve k L * u^2 := by
  unfold height linearShift
  ring

theorem shifted_zero (k : ℕ) (L x : ℝ) (p : Spectrum m) (j : ℕ) :
    shiftedSum k L x p 0 j = moment p j := by simp [shiftedSum,moment]

theorem shifted_succ (k : ℕ) (L x : ℝ) (p : Spectrum m) (s j : ℕ) :
    shiftedSum k L x p (s+1) j =
    height k L x * shiftedSum k L x p s j +
    linearShift k L x * shiftedSum k L x p s (j+1) -
    curve k L * shiftedSum k L x p s (j+2) := by
  unfold shiftedSum
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ (height _ _ _),quadratic_shift k L x (-log (p i)),pow_succ,pow_add _ j 2]
  ring

theorem moment_nonneg (p : Spectrum m) (j : ℕ) : 0 ≤ moment p j :=
  sum_nonneg fun i _ => mul_nonneg (p.nonneg _) (pow_nonneg
    (info_nonneg (p.nonneg i) (p.le_one i)) _)

theorem moment_size (p : Spectrum m) (j : ℕ) : |moment p j| ≤ polyBound m 0 j := by
  rw [abs_of_nonneg (moment_nonneg p j),polyBound]
  have h := sum_le_sum (s:=univ) fun i _ => info_moment (p.nonneg i) (p.le_one i) j
  simpa only [moment,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

theorem shifted_difference (k : ℕ) (L x : ℝ) (p r : Spectrum m) (s j : ℕ) :
    shiftedSum k L x p (s+1) j - shiftedSum k L x r (s+1) j =
    height k L x * (shiftedSum k L x p s j - shiftedSum k L x r s j) +
    linearShift k L x * (shiftedSum k L x p s (j+1) - shiftedSum k L x r s (j+1)) -
    curve k L * (shiftedSum k L x p s (j+2) - shiftedSum k L x r s (j+2)) := by
  rw [shifted_succ,shifted_succ]
  ring

end Borrowing
