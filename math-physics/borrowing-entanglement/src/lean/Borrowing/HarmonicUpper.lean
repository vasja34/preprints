module

public import Borrowing.Harmonic

@[expose] public section

/-! Upper controls completing the two-sided quadrature estimates. -/
noncomputable section
namespace Borrowing
open Real Finset

theorem harmonic_upper (n : ℕ) : ∑ i ∈ range n, 1/rankX i ≤ 1+log n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    have h := sum_le_sum (s:=range n) fun i _ => (log_increment i).1
    rw [sum_range_sub, rank_log_zero, sub_zero] at h
    rw [Nat.cast_add_one,show rankX 0=1 by simp [rankX],div_one,add_comm]
    exact add_le_add_right h _

theorem neg_cosine_increment (n i : ℕ) :
    -(slope (2*frequency n) (rankT i) / rankX i) ≤
    -(wave (2*frequency n) (rankT (i+1)) - wave (2*frequency n) (rankT i)) +
    25*(1/rankX i-1/rankX (i+1)) := by
  let a := 2*frequency n
  let d := rankT (i+1)-rankT i
  let c := slope a (rankT i)
  have hp : 0 < a := mul_pos (by norm_num) (freq_pos n)
  have h := (abs_le.mp (translated_wave hp (rankT i) d)).2
  rw [show rankT i+d=rankT (i+1) by unfold d; ring] at h
  have hr : a ≤ 4 := by unfold a; linarith [freq_le n]
  have hs : -c*(1/rankX i-d) ≤ 1/rankX i-d :=
    mul_le_of_le_one_left (sub_nonneg.mpr (log_increment i).2)
      ((neg_le_abs c).trans (slope_bound a _))
  have hl : 1/rankX (i+1) ≤ d := (log_increment i).1
  have hd : d^2 ≤ _ := squared_step i
  change -(c/rankX i) ≤ -(wave a (rankT (i+1))-wave a (rankT i)) + _
  rw [div_eq_mul_one_div]
  unfold c at *
  linarith only [h,hs,hl,hd,mul_le_mul_of_nonneg_right hr (sq_nonneg d)]

theorem cosine_sum_lower (n : ℕ) :
    -28 ≤ ∑ i ∈ range n, slope (2*frequency n) (rankT i) / rankX i := by
  have hp := mul_pos (show 0 < (2:ℝ) by norm_num) (freq_pos n)
  have hs := sum_le_sum (s:=range n) fun i _ => neg_cosine_increment n i
  rw [sum_add_distrib,sum_neg_distrib,sum_neg_distrib,
    sum_range_sub (fun i => wave (2*frequency n) (rankT i)),← mul_sum,
    sum_range_sub' (fun i => 1/rankX i)] at hs
  have hzero : wave (2*frequency n) (log n) = 0 := by
    rw [wave,mul_assoc,freq_end,sin_two_pi,zero_div]
  have ht : rankT n - log n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl|h
    · simp [rank_log_zero]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [Nat.cast_add_one]
    exact (log_step k).2.1
  have ht' : log n ≤ rankT n := by
    rcases Nat.eq_zero_or_pos n with rfl|h
    · simp [rank_log_zero]
    exact log_le_log (by positivity) (by simp [rankX])
  have hd := wave_diff hp (rankT n) (log n)
  rw [hzero, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht')] at hd
  have hx : wave (2*frequency n) (rankT 0) ≤ 2 := by
    rw [rank_log_zero]
    simpa using wave_left hp le_rfl
  have h1 := rank_pos n
  have h2 : rankX 0 = 1 := by simp [rankX]
  rw [h2,div_one] at hs
  linarith only [hs,(abs_le.mp hd).1,ht,hx,show 0 < 1/rankX n by positivity]

end Borrowing
