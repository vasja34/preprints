module

public import Borrowing.Information

@[expose] public section

/-! The norm of the information observable for an arbitrary unit list. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} {x : ℝ}

def momentMajorant (k : ℕ) : ℝ := 2^k+4^k*(k.factorial:ℝ)
def bump (k : ℕ) (x : ℝ) := x*(1+info x)^k

theorem bump_pos (k : ℕ) (hx : 0 ≤ x) (hi : 0 ≤ info x) : 0 ≤ bump k x := by
  unfold bump
  positivity

theorem tiny_bump (k : ℕ) [NeZero n] (hx : 0 ≤ x) (hi : 1+2*log n < info x) :
    x^2 * (1+info x)^k ≤ 4^k*(k.factorial:ℝ)/n := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 2≠0),zero_mul]; positivity
  have hi' : 1 ≤ info x := by linarith [log_natCast_nonneg n]
  have hx' : info x/2 = -log x := by rw [info,log_pow]; push_cast; ring
  have hv := pow_div_factorial_le_exp _ (show 0 ≤ info x/2 by linarith) k
  rw [hx',exp_neg,exp_log h,← one_div,div_le_div_iff₀ (by positivity) h] at hv
  have ht := pow_le_pow_left₀ (show 0 ≤ 1+info x by linarith)
    (show 1+info x ≤ 4*(-log x) by linarith) k
  rw [mul_pow] at ht
  have hl : x*n ≤ 1 := by
    rw [← exp_log (mul_pos h hn),exp_le_one_iff,log_mul h.ne' hn.ne']
    linarith
  rw [le_div_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ x^2*n by positivity),
    mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ x*n*4^k by positivity),
    mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ 4^k*k.factorial by positivity)]

theorem information_magnitude (k : ℕ) [NeZero n] {u : Fin n → ℝ}
    (hu : ∑ i, u i^2 = 1) (hp : ∀ i, 0 ≤ u i) :
    ∑ i, u i^2*(1+info (u i))^k ≤ momentMajorant k * (1+log n)^k := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hl := log_natCast_nonneg n
  have h : ∀ i, u i^2*(1+info (u i))^k ≤
      u i^2 * (2*(1+log n))^k + 4^k*(k.factorial:ℝ)/n := by
    intro i
    have hi := info_pos hu i
    rcases le_total (1+info (u i)) (2*(1+log n)) with hx|hx
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx k)
        (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    rcases hx.eq_or_lt with he|he
    · rw [he]; exact le_add_of_nonneg_right (by positivity)
    exact (tiny_bump k (hp i) (by linarith : 1+2*log n < info (u i))).trans
      (le_add_of_nonneg_left (by positivity))
  apply (sum_le_sum (s:=univ) fun i _ => h i).trans
  rw [sum_add_distrib,← sum_mul,hu,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hn.ne',momentMajorant,mul_pow,add_mul]
  exact add_le_add_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))) _

theorem length_bump (k : ℕ) [NeZero n] {u : Fin n → ℝ}
    (hu : ∑ i, u i^2 = 1) (hp : ∀ i, 0 ≤ u i) :
    lengthOf (fun i => bump k (u i)) ≤ √(momentMajorant (k*2)) * (1+log n)^k := by
  have hl := log_natCast_nonneg n
  have hc : 0 ≤ momentMajorant (k*2) := by unfold momentMajorant; positivity
  apply (sq_le_sq₀ (length_nonneg _) (by positivity)).mp
  simp only [length_sq,bump,mul_pow,sq_sqrt hc,← pow_mul]
  exact information_magnitude (k*2) hu hp

end Borrowing
