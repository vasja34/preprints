module

public import Borrowing.Design

@[expose] public section

/-! Elementary logarithmic quadrature for sine samples. -/
noncomputable section
namespace Borrowing
open Real Finset

def rankX (i : ℕ) : ℝ := (i:ℝ)+1
def rankT (i : ℕ) := log (rankX i)

theorem rank_one (i : ℕ) : 1 ≤ rankX i := by simp [rankX]
theorem rank_pos (i : ℕ) : 0 < rankX i := zero_lt_one.trans_le (rank_one i)
theorem rank_next (i : ℕ) : rankX (i+1) = rankX i + 1 := by simp [rankX]
theorem rank_log_nonneg (i : ℕ) : 0 ≤ rankT i := log_nonneg (rank_one i)
theorem rank_log_zero : rankT 0 = 0 := by simp [rankT,rankX]

theorem log_increment (i : ℕ) :
    1/rankX (i+1) ≤ rankT (i+1) - rankT i ∧ rankT (i+1) - rankT i ≤ 1/rankX i := by
  have h := rank_pos i
  have h' := rank_pos (i+1)
  unfold rankT
  have a := log_le_sub_one_of_pos (div_pos h' h)
  have b := log_le_sub_one_of_pos (div_pos h h')
  rw [log_div h'.ne' h.ne',le_sub_iff_add_le,le_div_iff₀ h,rank_next] at a
  rw [log_div h.ne' h'.ne',le_sub_iff_add_le,le_div_iff₀ h',rank_next] at b
  rw [le_div_iff₀ h,div_le_iff₀ h',rank_next]
  constructor <;> linarith

theorem log_step (i : ℕ) :
    0 ≤ rankT (i+1)-rankT i ∧ rankT (i+1)-rankT i ≤ 1 ∧
    1/rankX i ≤ 2*(rankT (i+1)-rankT i) := by
  obtain ⟨l,r⟩ := log_increment i
  have hp := rank_pos i
  have hq := rank_pos (i+1)
  have h₁ : 1/rankX i ≤ 2/rankX (i+1) := by
    rw [div_le_div_iff₀ hp hq, rank_next]
    linarith [rank_one i]
  rw [show (2:ℝ)/rankX (i+1) = 2*(1/rankX (i+1)) by ring] at h₁
  exact ⟨(by positivity : 0 ≤ 1/rankX (i+1)).trans l, r.trans ((div_le_one hp).mpr (rank_one i)),
    h₁.trans (by linarith)⟩

theorem squared_step (i : ℕ) :
    (rankT (i+1)-rankT i)^2 ≤ 2*(1/rankX i-1/rankX (i+1)) := by
  refine (pow_le_pow_left₀ (log_step i).1 (log_increment i).2 2).trans ?_
  rw [rank_next]
  have := rank_pos i
  field_simp
  linarith [rank_one i]

theorem harmonic_lower (n : ℕ) :
    log n ≤ ∑ i ∈ range n, 1/rankX i := by
  have hs := sum_le_sum (s:=range n) fun i _ => (log_increment i).2
  rw [sum_range_sub, rank_log_zero,sub_zero] at hs
  refine le_trans ?_ hs
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp [rank_log_zero]
  · exact log_le_log (by positivity) (by simp [rankX])

theorem freq_le (n : ℕ) : frequency n ≤ 2 := by
  have h := log_natCast_nonneg n
  rw [frequency, div_le_iff₀ (by positivity)]
  linarith [pi_lt_four]

theorem cosine_increment (n i : ℕ) :
    slope (2*frequency n) (rankT i) / rankX i ≤
    (wave (2*frequency n) (rankT (i+1)) - wave (2*frequency n) (rankT i)) +
    25*(1/rankX i-1/rankX (i+1)) := by
  let a := 2*frequency n
  let d := rankT (i+1)-rankT i
  let c := slope a (rankT i)
  have hp : 0 < a := mul_pos (by norm_num) (freq_pos n)
  have h := (abs_le.mp (translated_wave hp (rankT i) d)).1
  rw [show rankT i+d=rankT (i+1) by unfold d; ring] at h
  have hr : a ≤ 4 := by unfold a; linarith [freq_le n]
  have hs : c*(1/rankX i-d) ≤ 1/rankX i-d :=
    mul_le_of_le_one_left (sub_nonneg.mpr (log_increment i).2) (le_trans (le_abs_self _) (slope_bound _ _))
  have hl : 1/rankX (i+1) ≤ d := (log_increment i).1
  have hd : d^2 ≤ _ := squared_step i
  change c/rankX i ≤ wave a (rankT (i+1))-wave a (rankT i) + _
  rw [div_eq_mul_one_div]
  unfold c at *
  linarith only [h,hs,hl,hd,mul_le_mul_of_nonneg_right hr (sq_nonneg d)]

theorem cosine_sum (n : ℕ) :
    ∑ i ∈ range n, slope (2*frequency n) (rankT i) / rankX i ≤ 28 := by
  have hp := mul_pos (show 0 < (2:ℝ) by norm_num) (freq_pos n)
  have hs := sum_le_sum (s:=range n) fun i _ => cosine_increment n i
  rw [sum_add_distrib,sum_range_sub (fun i => wave (2*frequency n) (rankT i)),← mul_sum,sum_range_sub' (fun i => 1/rankX i)] at hs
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
  have hx : -2 ≤ wave (2*frequency n) (rankT 0) := by
    rw [rank_log_zero,wave,le_div_iff₀ hp]
    have hv := abs_sin_le_abs (x:=2*frequency n*(0+2))
    rw [abs_of_pos (mul_pos hp (show (0:ℝ)<0+2 by norm_num))] at hv
    linarith [(abs_le.mp hv).1]
  have h1 := rank_pos n
  have h2 : rankX 0 = 1 := by simp [rankX]
  rw [h2,div_one] at hs
  linarith only [hs, (abs_le.mp hd).2, ht,hx,show 0 < 1/rankX n by positivity]

end Borrowing
