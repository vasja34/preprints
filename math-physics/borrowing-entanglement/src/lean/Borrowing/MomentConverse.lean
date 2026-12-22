module

public import Borrowing.Hierarchy

@[expose] public section

/-! Triangular inversion also bounds all discrepancies without exact lower-order matching. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n k : ℕ}

theorem product_expansion (w : Catalyst n) (p : Spectrum m) (k : ℕ) :
    listMoment (branch w p) k =
      (∑ j ∈ range k, moment p j * listMoment w (k-j) * (k.choose j:ℝ)) + moment p k := by
  rw [listMoment,mean_branch]
  have h : ∀ i, ∑ j, w i^2*p j*(info (w i)+ -log (p j))^k =
      w i^2 * (∑ j ∈ range (k+1), moment p j * info (w i)^(k-j) * (k.choose j:ℝ)) := by
    intro i
    rw [← shifted_moment,mul_sum]
    simp only [mul_assoc]
  simp only [h,mul_sum]
  rw [sum_comm,sum_range_succ]
  have he : ∀ j, ∑ i, w i^2*(moment p j * info (w i)^(k-j)*(k.choose j:ℝ)) =
      moment p j * listMoment w (k-j) * (k.choose j:ℝ) := by
    intro j
    simp only [listMoment,mean,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hz : listMoment w 0 = 1 := by simp [listMoment,mean,w.unit]
  simp only [he]
  rw [Nat.sub_self,hz,Nat.choose_self,Nat.cast_one,mul_one,mul_one]

theorem moment_power_bound [NeZero n] [NeZero m] (w : Catalyst n) (j : ℕ) :
    |listMoment w j| ≤ momentMajorant j * (1+log (↑(n*m) : ℝ))^j := by
  have hz : 0 ≤ listMoment w j := by
    unfold listMoment mean
    exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg (info_pos w.unit i) j)
  have h1 : listMoment w j ≤ ∑ i, w i ^ 2*(1+info (w i))^j := by
    unfold listMoment mean
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (info_pos w.unit _) (by linarith) _) (sq_nonneg _)
  have ht : (n:ℝ) ≤ ↑(n*m) := by
    exact_mod_cast Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne m))
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [abs_of_nonneg hz]
  exact (h1.trans (information_magnitude j w.unit w.nonneg)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _))
      (add_le_add_right (log_le_log hp ht) _) _) (by unfold momentMajorant; positivity))

def momentModulus : ℕ → ℝ
  | k => momentFactor k + ∑ j ∈ (range k).attach,
      momentModulus j.val * momentMajorant (k-j.val) * (k.choose j.val:ℝ)
termination_by k => k
decreasing_by exact mem_range.mp j.property

theorem modulus_pos (k : ℕ) : 0 < momentModulus k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [momentModulus]
    apply add_pos_of_pos_of_nonneg
    · unfold momentFactor momentMajorant
      positivity
    · apply sum_nonneg
      intro j _
      have := ih j.val (mem_range.mp j.property)
      unfold momentMajorant
      positivity

theorem modulus_step (k : ℕ) :
    momentModulus k = momentFactor k +
      ∑ j ∈ range k, momentModulus j * momentMajorant (k-j) * (k.choose j:ℝ) := by
  rw [momentModulus,← sum_attach _ (fun j : ℕ => momentModulus j *
    momentMajorant (k-j) * (k.choose j:ℝ))]


theorem abs_le_of_add_left {a b c : ℝ} (h : |a+b| ≤ c) : |b| ≤ c+|a| := by
  simpa only [add_sub_cancel_left] using
    (abs_sub (a+b) a).trans (add_le_add_left h |a|)

theorem unconditional_moments (k : ℕ) [NeZero n] [NeZero m] (r p : Spectrum m) :
    |moment p k - moment r k| ≤ momentModulus k * (1+log (↑(n*m):ℝ))^k * best n r p := by
  obtain ⟨w,he⟩ := best_attained (n:=n) r p
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have ht := moment_lipschitz k (branch_unit w p) (branch_unit w r)
      (branch_nonneg w p) (branch_nonneg w r)
    change _ ≤ momentFactor k * (1+log (↑(n*m):ℝ))^k * cost w p r at ht
    rw [cost_symm,he,product_expansion,product_expansion,add_sub_add_comm,
      ← sum_sub_distrib] at ht
    apply (abs_le_of_add_left ht).trans
    rw [modulus_step,add_mul,add_mul,sum_mul,sum_mul]
    refine add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_))
    intro j hj
    have hjk := mem_range.mp hj
    rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k.choose j))]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul (ih j hjk) (moment_power_bound (m:=m) w (k-j)) (abs_nonneg _)
        ((abs_nonneg _).trans (ih j hjk))) (Nat.cast_nonneg (α:=ℝ) _)).trans
    conv_rhs => arg 1; arg 2; rw [← Nat.add_sub_of_le hjk.le, pow_add]
    exact le_of_eq (by ring)

end Borrowing
