module

public import Borrowing.Harmonic

@[expose] public section

/-! Square summability of the two endpoint errors in logarithmic rank. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {a x y t : ℝ} {n : ℕ}

theorem chord_half (hx : 0 ≤ x) (h : x ≤ π/2) : x ≤ 2*sin x := by
  have he : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  linarith only [mul_le_sin hx h,mul_le_mul_of_nonneg_right he hx]

theorem endpoint_chord (ht : 0 ≤ t) (hu : t ≤ log n) :
    1+t ≤ 2*(1+wave (frequency n) t) ∨ 2+log n-t ≤ 2*(1+wave (frequency n) t) := by
  have hp := freq_pos n
  have hend := freq_end n
  have hg := mul_le_mul_of_nonneg_left (add_le_add_left hu 2) hp.le
  rcases le_total (frequency n*(t+2)) (π/2) with h|h
  · left
    have hx := chord_half (by positivity) h
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm, mul_add (frequency n) 1 (wave _ _), wave, mul_div_cancel₀ _ hp.ne']
    linarith
  · right
    have hx := chord_half (show 0 ≤ π-frequency n*(t+2) by linarith) (by linarith)
    rw [sin_pi_sub] at hx
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm _ 2, mul_add, wave, mul_div_cancel₀ _ hp.ne']
    linarith

theorem reciprocal_step {d : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hx : 0 < x) (hh : 1/x ≤ 2*d) :
    1/(a^2*x) ≤ 4*(1/a-1/(a+d)) := by
  have h0 := zero_lt_one.trans_le ha
  have h1 := (div_le_iff₀ hx).mp hh
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h1 h0.le,ha,hd']

def leftPotential (i : ℕ) := 1/(1+rankT i)
def rightPotential (n i : ℕ) := 1/(2+log n-rankT i)
def edgeMass (n i : ℕ) := 1 / ((1+wave (frequency n) (rankT i))^2*rankX i)

theorem edge_step (i : ℕ) (hi : i < n) :
    edgeMass n i ≤ 16*(leftPotential i-leftPotential (i+1)) +
      16*(rightPotential n (i+1)-rightPotential n i) := by
  have ht := rank_log_nonneg i
  have hx := rank_pos i
  have hu : rankT i ≤ log n := log_le_log hx (by unfold rankX; exact_mod_cast hi)
  have hw := wave_nonneg (freq_pos n) ht
    ((mul_le_mul_of_nonneg_left (add_le_add_left hu _) (freq_pos n).le).trans_eq (freq_end n))
  obtain ⟨hd,hstep,hdel⟩ := log_step i
  have la : 1 ≤ 1+rankT i := by linarith
  have ra : 1 ≤ 2+log n-rankT (i+1) := by linarith
  have hl := reciprocal_step la hd hstep hx hdel
  have hr := reciprocal_step ra hd hstep hx hdel
  rw [show 1+rankT i+(rankT (i+1)-rankT i) = 1+rankT (i+1) by ring] at hl
  rw [show 2+log n-rankT (i+1)+(rankT (i+1)-rankT i) = 2+log n-rankT i by ring] at hr
  unfold leftPotential rightPotential edgeMass
  have hp : 0 < 2+log n-rankT (i+1) := by linarith
  have hbound {b : ℝ} (hb : 0 < b) (h : b ≤ 2*(1+wave (frequency n) (rankT i))) :
      1 / ((1+wave (frequency n) (rankT i))^2*rankX i) ≤ 4 * (1/(b^2*rankX i)) := by
    field_simp
    linarith only [pow_le_pow_left₀ hb.le h 2]
  rcases endpoint_chord ht hu with h|h
  · linarith only [hl,hr,hbound (by positivity) h,
      (show 0 < 1/((2+log n-rankT (i+1))^2*rankX i) by positivity)]
  · have h' : 2+log n-rankT (i+1) ≤ 2*(1+wave (frequency n) (rankT i)) := by linarith
    linarith only [hl,hr,hbound hp h',
      (show 0 < 1/((1+rankT i)^2*rankX i) by positivity)]

theorem edge_sum (n : ℕ) : ∑ i ∈ range n, edgeMass n i ≤ 32 := by
  have h := sum_le_sum (s:=range n) fun i hi => edge_step i (mem_range.mp hi)
  rw [sum_add_distrib,← mul_sum,← mul_sum, sum_range_sub',sum_range_sub (rightPotential n)] at h
  have ht : rankT n - log n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl|hpos
    · simp [rank_log_zero]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [Nat.cast_add_one]
    exact (log_step k).2.1
  have he : 1 ≤ 2+log n-rankT n := by linarith
  have upper : rightPotential n n ≤ 1 := (div_le_one (by linarith)).mpr he
  have left : 0 ≤ leftPotential n := by
    have := rank_log_nonneg n
    unfold leftPotential
    positivity
  have right : 0 ≤ rightPotential n 0 := by
    have := log_natCast_nonneg n
    unfold rightPotential
    rw [rank_log_zero, sub_zero]
    positivity
  rw [show leftPotential 0 = 1 by simp [leftPotential,rank_log_zero]] at h
  linarith only [h,upper,left,right]

end Borrowing
