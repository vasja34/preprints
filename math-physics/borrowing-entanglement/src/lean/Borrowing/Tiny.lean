module

public import Borrowing.CappedFlow
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The first-order equation and a failed prescription with an exact small probability. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m : ℕ}

theorem forced_shift (p : Spectrum m) {u : Fin m → ℝ} {f c b : ℝ} (hc : c ≠ 0)
    (hs : ∑ j, p j * u j = 0)
    (h : ∀ j, -log (p j) * c + u j*f/2 = b*c) : b = entropy p := by
  apply mul_right_cancel₀ hc
  have he : ∑ j, p j * (-log (p j)*c + u j*f/2) = ∑ j, p j*(b*c) :=
    sum_congr rfl fun i _ => congrArg (p i * ·) (h i)
  have hg (i : Fin m) : p i * (-log (p i)*c + u i*f/2) =
      p i * -log (p i)*c + p i*u i*(f/2) := by ring
  simp only [hg,sum_add_distrib,← sum_mul,hs,zero_mul,add_zero,p.unit,one_mul] at he
  exact he.symm

def directChange (p : Spectrum m) (R : ℝ) (j : Fin m) := 2*R*(entropy p - -log (p j))

theorem uncapped_shift (p : Spectrum m) {f : ℝ} (hf : f ≠ 0) (c : ℝ) :
    (∑ j, p j*directChange p (c/f) j = 0) ∧
    ∀ j, -log (p j)*c + directChange p (c/f) j*f/2 = entropy p*c := by
  constructor
  · have he (j) : p j*directChange p (c/f) j =
        2*(c/f)*(p j * entropy p-p j * -log (p j)) := by unfold directChange; ring
    simp only [he,← mul_sum,sum_sub_distrib,← sum_mul,p.unit,one_mul]
    rw [entropy,sub_self,mul_zero]
  intro j
  unfold directChange
  field_simp
  ring

def tinySplit : Spectrum 2 :=
  ⟨![999999/1000000,1/1000000],by intro i; fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_two]⟩

set_option maxRecDepth 4096 in
theorem tiny_shift : 13.8 < -log (tinySplit 1) ∧ -log (tinySplit 1) < 18 := by
  rw [show tinySplit 1 = (1000000:ℝ)⁻¹ by norm_num [tinySplit],← log_inv,inv_inv]
  rw [lt_log_iff_exp_lt (by norm_num),log_lt_iff_lt_exp (by norm_num)]
  constructor
  · have hg : exp (13.8:ℝ)^5 = exp 1 ^ 69 := by
      rw [← exp_natCast_mul,← exp_natCast_mul]
      norm_num
    have h : exp 1 ^ 69 < (2.72:ℝ) ^ 69 := pow_lt_pow_left₀ (show exp 1 < 2.72 by linarith only [exp_one_lt_d9])
      (exp_pos 1).le (by decide : (69:ℕ) ≠ 0)
    by_contra! h'
    have ht := pow_le_pow_left₀ (by norm_num) h' 5
    rw [hg] at ht
    exact (not_lt.mpr ht) (h.trans (by norm_num))
  rw [show (18:ℝ) = (18:ℕ)* (1:ℝ) by norm_num,exp_natCast_mul]
  exact (by norm_num : (1000000:ℝ) < 2.7^18).trans
    (pow_lt_pow_left₀ (by linarith only [exp_one_gt_d9]) (by norm_num) (by decide))

theorem tiny_entropy : entropy tinySplit < 0.001 := by
  have hs : tinySplit 1 = 1/1000000 := by norm_num [tinySplit]
  have ht : tinySplit 0 = 999999/1000000 := by norm_num [tinySplit]
  have hx : 0 < tinySplit 0 := by rw [ht]; norm_num
  have he := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at he
  have hm := mul_le_mul_of_nonneg_left he hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne',mul_one] at hm
  have hu := mul_le_mul_of_nonneg_left tiny_shift.2.le (tinySplit.nonneg 1)
  rw [entropy,Fin.sum_univ_two]
  linarith only [hs,ht,hm,hu]

theorem tiny_failure (n : ℕ) :
    1+directChange tinySplit (1/10) 1 < 0 ∧
      0 < 1+correction n tinySplit 1 126 ∧
      0 < (cappedAllocation n tinySplit).weights.rate 1 (exp 126) := by
  refine ⟨?_,?_,?_⟩
  · unfold directChange
    linarith only [tiny_entropy,tiny_shift.1]
  · linarith only [(abs_le.mp (correction_size n tinySplit 1 126)).1]
  · exact lt_of_lt_of_le (by norm_num [tinySplit] : 0 < tinySplit 1/2)
      (allocation_rate (cappedAdjustment n tinySplit) 1 (exp 126)).1

end Borrowing
