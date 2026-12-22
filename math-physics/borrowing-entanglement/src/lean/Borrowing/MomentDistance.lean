module

public import Borrowing.InformationSize

@[expose] public section

/-! Moment continuity is Lipschitz in amplitudes, also at zero. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {x y : ℝ}

theorem smaller_log (hy : 0 < y) (h : y ≤ x) :
    info x ≤ info y ∧ y * (info y-info x) ≤ 2*(x-y) := by
  have hx := hy.trans_le h
  have hm := log_le_log hy h
  have hr := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne',le_sub_iff_add_le,le_div_iff₀ hy] at hr
  simp only [info, log_pow,Nat.cast_ofNat]
  constructor <;> linarith

theorem single_moment_increment (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : 0 ≤ info x) (h2 : 0 ≤ info y) (h : y ≤ x) :
    |x^2*info x^k - y^2*info y^k| ≤ 2*((k:ℝ)+1)*(bump k x + bump k y)*(x-y) := by
  have hc : 0 ≤ x-y := sub_nonneg.mpr h
  have hz : 0 ≤ bump k x := bump_pos _ hx h1
  have hu : 0 ≤ bump k y := bump_pos _ hy h2
  have hs : (x^2-y^2)*info x^k ≤ 2*bump k x*(x-y) := by
    rw [sq_sub_sq,bump]
    have hpow := pow_le_pow_left₀ h1 (show info x ≤ 1+info x by linarith) k
    have hm := mul_le_mul (show x+y ≤ 2*x by linarith) hpow (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hm hc]
  have ht : |y^2*(info y^k-info x^k)| ≤ 2*k*bump k y*(x-y) := by
    rcases hy.eq_or_lt with hz'|hz'
    · rw [← hz',zero_pow (by decide : 2≠0),zero_mul,abs_zero]
      rw [bump,zero_mul,mul_zero,zero_mul]
    obtain ⟨ha,hb⟩ := smaller_log hz' h
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg y)
      (sub_nonneg.mpr (pow_le_pow_left₀ h1 ha k))),bump]
    linarith only [mul_le_mul_of_nonneg_left (power_increment h1 ha k) (sq_nonneg y),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ y*k*(1+info y)^k by positivity)]
  rw [show x^2*info x^k - y^2*info y^k =
    (x^2-y^2)*info x^k - y^2*(info y^k-info x^k) by ring]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h 2))
    (pow_nonneg h1 k))]
  linarith only [ht,hs,mul_nonneg hu hc,
    mul_nonneg (show 0 ≤ (k:ℝ)*bump k x by positivity) hc]

theorem moment_increment (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : 0 ≤ info x) (h2 : 0 ≤ info y) :
    |x^2*info x^k-y^2*info y^k| ≤ 2*((k:ℝ)+1)*(bump k x + bump k y)*|x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact single_moment_increment k hx hy h1 h2 h
  · rw [abs_sub_comm,add_comm (bump k x),abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
    exact single_moment_increment k hy hx h2 h1 h

def momentFactor (k : ℕ) := 4*((k:ℝ)+1)*√(momentMajorant (k*2))

theorem moment_lipschitz (k : ℕ) [NeZero n] {u v : Fin n → ℝ}
    (hu : ∑ i, u i^2 = 1) (hv : ∑ i, v i^2 = 1)
    (hu' : ∀ i, 0 ≤ u i) (hv' : ∀ i, 0 ≤ v i) :
    |listMoment u k-listMoment v k| ≤
      momentFactor k * (1+log n)^k * lengthOf (fun i => u i-v i) := by
  unfold listMoment mean
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => moment_increment k (hu' i) (hv' i)
    (info_pos hu i) (info_pos hv i)).trans
  simp only [mul_assoc,← mul_sum]
  rw [← mul_assoc]
  have hp : (0:ℝ) ≤ 2*(k+1:ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans
  apply (mul_le_mul_of_nonneg_left (length_cauchy (fun i => bump k (u i)+bump k (v i))
    (fun i => |u i-v i|)) hp).trans
  have he := (length_add (fun i => bump k (u i)) (fun i => bump k (v i))).trans
    (add_le_add (length_bump k hu hu') (length_bump k hv hv'))
  have ha : lengthOf (fun i => |u i-v i|) = lengthOf (fun i => u i-v i) := by
    simp only [lengthOf,sq_abs]
  rw [ha]
  unfold momentFactor
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (length_nonneg (fun i => u i-v i))) hp]

theorem moment_lower [NeZero n] [NeZero m] {k : ℕ} {r p : Spectrum m} (h : agrees k r p) :
    |moment p k - moment r k| ≤ momentFactor k * (1+log ((n*m:ℕ):ℝ))^k * best n r p := by
  obtain ⟨w,he⟩ := best_attained (n:=n) r p
  rw [← he,cost_symm,← cancel_product w h]
  exact moment_lipschitz k (branch_unit w p) (branch_unit w r)
    (branch_nonneg w p) (branch_nonneg w r)

end Borrowing
