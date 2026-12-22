module

public import Borrowing.MomentConverse

@[expose] public section

/-! A finite-rank comparison to the best choice, also for moving input spectra. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n k j : ℕ}

def compareTerm (m k j : ℕ) : ℝ :=
  2^(k-j)*momentModulus j*(2+log m)^j

def compareBudget (m k : ℕ) := ∑ j ∈ range (k+1), compareTerm m k j

theorem term_positive (m k j : ℕ) : 0 < compareTerm m k j := by
  have := log_natCast_nonneg m
  have := modulus_pos j
  unfold compareTerm
  positivity

theorem compare_nonneg (m k : ℕ) : 0 ≤ compareBudget m k :=
  sum_nonneg fun j _ => (term_positive m k j).le

theorem detect_discrepancy [NeZero n] [NeZero m] (hl : 1 ≤ log n)
    (r p : Spectrum m) (hj : j ≤ k) :
    (1+log n)^(k-j)*|moment p j - moment r j| ≤
      compareBudget m k * ((log n)^k * best n r p) := by
  have hp := zero_lt_one.trans_le hl
  have hc := modulus_pos j
  have hd := best_nonneg (n:=n) r p
  have he := pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg (n*m)))
    (log_size (m:=m) hl) j
  have hu := (unconditional_moments (n:=n) j r p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le) hd)
  apply (mul_le_mul (pow_le_pow_left₀ (show 0 ≤ 1+log n by positivity)
    (show 1+log n ≤ 2*log n by linarith) (k-j)) hu (abs_nonneg _) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (single_le_sum (f:=compareTerm m k) (fun i _ => (term_positive m k i).le)
      (mem_range.mpr (Nat.lt_succ_of_le hj))) (show 0 ≤ (log n)^k*best n r p by positivity))
  unfold compareTerm
  rw [mul_pow,mul_pow]
  conv_rhs => arg 2; arg 1; rw [← Nat.sub_add_cancel hj, pow_add]
  exact le_of_eq (by ring)

theorem compare_best (m k n : ℕ) [NeZero m] [NeZero k] [NeZero n] (hl : width k ≤ log n)
    (r p : Spectrum m) :
    (log n)^k * cost (profile k n) r p ≤
      momentBudget m k * (1 + compareBudget m k * ((log n)^k * best n r p)) := by
  apply moment_accuracy m k n hl
  have := compare_nonneg m k
  have := best_nonneg (n:=n) r p
  have := log_natCast_nonneg n
  refine ⟨le_add_of_nonneg_right (by positivity),fun j hj => ?_⟩
  exact (detect_discrepancy (by linarith [width_ge k] : 1 ≤ log n) r p hj.le).trans
    (le_add_of_nonneg_left zero_le_one)

end Borrowing
