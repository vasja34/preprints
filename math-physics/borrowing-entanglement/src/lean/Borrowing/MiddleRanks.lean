module

public import Borrowing.PolynomialList
public import Borrowing.HarmonicUpper

@[expose] public section

/-! A telescoping weight below the harmonic measure of the middle ranks. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {k n : ℕ} {L x : ℝ}

def slice (L t : ℝ) := min (3*L/4) (max (L/4+1) t)
def increment (L : ℝ) (i : ℕ) := slice L (rankT (i+1)) - slice L (rankT i)

theorem increment_le (L : ℝ) (i : ℕ) : increment L i ≤ 1/rankX i := by
  obtain ⟨h1, h2⟩ := log_increment i
  have hp : 0 ≤ rankT (i+1)-rankT i := (log_step i).1
  unfold increment slice
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem increment_middle {i : ℕ} (hi : 0 < increment L i) :
    L/4 ≤ rankT i ∧ rankT i ≤ 3*L/4 := by
  have h := (log_step i).2.1
  unfold increment slice at hi
  simp only [min_def,max_def] at hi
  split_ifs at hi <;> constructor <;> linarith

theorem slice_mass (hl : 4 ≤ log n) :
    log n/4 ≤ ∑ i : Fin n, increment (log n) i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => increment (log n) i)]
  unfold increment
  rw [sum_range_sub (fun i => slice (log n) (rankT i)),rank_log_zero]
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hl)
  have he : log n ≤ rankT n := log_le_log hp (by simp [rankX])
  simp only [slice,min_def,max_def]
  split_ifs <;> linarith

theorem middle_height (k : ℕ) [NeZero k] (hL : width k ≤ L)
    (h : L/6 ≤ x) (h' : x ≤ 3*L/4) :
    L/(48*width k) ≤ height k L x := by
  have hw := width_pos k
  have hp := hw.trans_le hL
  have hc := curve_pos k hp.le
  have he := mul_le_mul h (show L/4 ≤ L-x by linarith) (by positivity) (by linarith)
  have ht := mul_le_mul_of_nonneg_left hL (show 0 ≤ curve k L * width k * L by positivity)
  have hs := congrArg (fun t : ℝ => t*L) (curve_scale k hp.le)
  unfold height
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hc hw).le,ht,hs,hw]

theorem weighted_entry (k : ℕ) [NeZero k] (hl : width k ≤ log n) (i : Fin n) :
    (log n/(48*width k))^(2*k) * increment (log n) i.val ≤ entry k i ^ 2 := by
  have hw := width_pos k
  have hp := hw.trans_le hl
  rcases le_or_gt (increment (log n) i.val) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (sq_nonneg _)
  obtain ⟨ha,hb⟩ := increment_middle h
  change log n/4 ≤ log (slot i) at ha
  change log (slot i) ≤ 3*log n/4 at hb
  obtain ⟨hc,hd⟩ := mass_location k i
  have hx := middle_height k hl (show log n/6 ≤ massLog k i by linarith) (hd.trans hb)
  have hi : increment (log n) i.val ≤ 1/slot i := increment_le _ _
  have hs := slot_pos i
  apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans
  rw [mul_one_div,div_le_iff₀' hs,entry_sq]
  exact pow_le_pow_left₀ (by positivity) hx _

theorem mass_energy_scale (k : ℕ) [NeZero k] (hl : width k ≤ log n) :
    (log n/(48*width k))^(2*k)*(log n/4) ≤ massEnergy k n := by
  have hw := width_pos k
  have hp := hw.trans_le hl
  apply (mul_le_mul_of_nonneg_left (slice_mass ((width_ge k).trans hl)) (by positivity)).trans
  rw [mul_sum]
  exact sum_le_sum fun i _ => weighted_entry k hl i

end Borrowing
