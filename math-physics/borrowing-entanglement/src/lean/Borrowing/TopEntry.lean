module

public import Borrowing.EqualEntropy

@[expose] public section

/-! The first sorted cell witnesses a slower order for the entropy-optimal sine list. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem branch_peak {w : Catalyst n} {p : Spectrum m} (hw : Antitone w)
    (hp : ∀ j, p j ≤ p 0) : branch w p 0 = w 0 * √(p 0) := by
  apply le_antisymm
  · unfold branch sorted product
    exact mul_le_mul (hw (Fin.zero_le _)) (sqrt_le_sqrt (hp _)) (sqrt_nonneg _) (w.nonneg _)
  · let e := Tuple.sortDesc (product w p)
    have h := branch_ordered w p (Fin.zero_le (e.symm (finProdFinEquiv (0,0))))
    simpa only [branch,sorted,Function.comp_apply,e,Equiv.apply_symm_apply,product,
      Equiv.symm_apply_apply] using h

omit [NeZero m] [NeZero n] in
theorem cell_lower (w : Catalyst n) (r p : Spectrum m) (i : Fin (n*m)) :
    |branch w p i-branch w r i| ≤ cost w r p := by
  rw [cost_symm,cost,← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (single_le_sum (f:=fun j => (branch w p j-branch w r j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

theorem high_origin (hl : 2 ≤ log n) : 1 ≤ raw n 0 := by
  have h := freq_pos n
  have ha : frequency n*(0+2) ≤ π/2 := by
    linarith only [freq_end n,mul_le_mul_of_nonneg_left hl h.le]
  have hb := mul_le_sin (by positivity : 0 ≤ frequency n*(0+2)) ha
  have he : 1 ≤ wave (frequency n) 0 := by
    rw [wave,le_div_iff₀ h]
    apply le_trans _ hb
    rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
    linarith only [mul_le_mul_of_nonneg_left pi_lt_four.le h.le]
  simpa [raw,sample] using he

theorem sine_origin (hl : 2 ≤ log n) :
    1 ≤ 8*log n^3 * sine n 0 ^ 2 := by
  have hn : 2 ≤ n := by
    by_contra! hh
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> norm_num at hl
  have he := energy_pos hn
  have ht := (sine_energy_upper n).trans
    (pow_le_pow_left₀ (by linarith : 0 ≤ log n+2) (by linarith : log n+2 ≤ 2*log n) 3)
  have hu := pow_le_pow_left₀ zero_le_one (high_origin hl) 2
  rw [sine_value hn,div_pow,sq_sqrt he.le,← mul_div_assoc,le_div_iff₀ he]
  have hp : 0 < log n := by linarith
  linarith only [ht,mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le 3)]

theorem sine_slower {r p : Spectrum m} (hr : ∀ j, r j ≤ r 0) (hp : ∀ j, p j ≤ p 0)
    (he : entropy r = entropy p) (hl : 56 ≤ log n) :
    (√(p 0)-√(r 0))^2/8 ≤ log n^3*cost (sine n) r p ^ 2 ∧
    log n^3*cost (sine n) r p ^ 2 ≤ upperBudget m ^ 2 := by
  have hw := sine_antitone (large_rank hl)
  have hv := cell_lower (sine n) r p 0
  rw [branch_peak hw hp,branch_peak hw hr,← mul_sub] at hv
  have hd := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,mul_pow] at hd
  have hh : 0 < log n := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hd (pow_nonneg hh.le 3),
      mul_le_mul_of_nonneg_right (sine_origin (by linarith : 2 ≤ log n)) (sq_nonneg (√(p 0)-√(r 0)))]
  · have hu := entropy_upper m n hl r p
    rw [gap,he,sub_self,abs_zero,mul_zero,zero_add,le_div_iff₀ (sqrt_pos_of_pos hh)] at hu
    have h2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hh.le (cost_nonneg _ _ _))
      (sqrt_nonneg _)) hu 2
    rw [mul_pow,mul_pow,sq_sqrt hh.le] at h2
    linarith only [h2]

theorem exact_sine_pair (hl : 56 ≤ log n) :
    (√(2/3)-√(1/2))^2/8 ≤ log n^3*cost (sine n) threeLeft threeRight ^ 2 ∧
    log n^3*cost (sine n) threeLeft threeRight ^ 2 ≤ upperBudget 3 ^ 2 := by
  apply sine_slower (r:=threeLeft) (p:=threeRight) _ _ (exact_entropy.1.trans exact_entropy.2.symm) hl
  · intro j; fin_cases j <;> norm_num [threeLeft]
  · intro j; fin_cases j <;> norm_num [threeRight]

end Borrowing
