module

public import Borrowing.Neighbors

@[expose] public section

/-! A comparison list depending on the chosen binary perturbation. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} {d : ℝ}

def geometricMass (n : ℕ) (d : ℝ) := ∑ i : Fin n, (lowerRatio d ^ i.val)^2

theorem geometric_positive (n : ℕ) [NeZero n] (d : ℝ) : 0 < geometricMass n d := by
  exact lt_of_lt_of_le (by simp : (0:ℝ) < (lowerRatio d ^ (0:Fin n).val)^2)
    (single_le_sum (f:=fun i : Fin n => (lowerRatio d ^ i.val)^2) (fun i _ => sq_nonneg _)
      (mem_univ 0))

def geometric (n : ℕ) [NeZero n] (d : ℝ) : Catalyst n :=
  ⟨fun i => lowerRatio d ^ i.val / √(geometricMass n d),
    fun _ => div_nonneg (pow_nonneg (sqrt_nonneg _) _) (sqrt_nonneg _), by
      have he := geometric_positive n d
      simp only [div_pow,sq_sqrt he.le]
      simp only [div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ he.ne'⟩

theorem geometric_charge [NeZero n] (hd : 0 ≤ d) (h : d ≤ 1/2) (l t : Fin n × Fin 2) :
    2*geometricMass n d * (productEntry (geometric n d) (splitPair d hd h) l -
      productEntry (geometric n d) fair t)^2 =
      (lowerRatio d ^ l.1.val*(if l.2 = 0 then upperRatio d else lowerRatio d) -
       lowerRatio d ^ t.1.val)^2 := by
  have he : √(splitPair d hd h l.2) =
      √(1/2)*(if l.2 = 0 then upperRatio d else lowerRatio d) := by
    rcases l with ⟨i,j⟩
    fin_cases j <;> simp [ (binary_roots hd h).1, (binary_roots hd h).2 ]
  have hz := geometric_positive n d
  rw [productEntry,productEntry,fair_value,he]
  simp only [geometric]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,div_pow,sq_sqrt hz.le,
    mul_assoc 2, mul_div_cancel₀ _ hz.ne']
  generalize lowerRatio d ^ l.1.val = x
  generalize lowerRatio d ^ t.1.val = y
  generalize (if l.2 = 0 then upperRatio d else lowerRatio d) = z
  linear_combination 2*(x*z-y)^2 * sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)

end Borrowing
