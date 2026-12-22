module

public import Borrowing.Quantile

@[expose] public section

/-! Bounds beyond the catalyst budget, including any zero branches. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ}

theorem populated_branch (p : Spectrum m) (k : Fin (n*m)) [NeZero m] :
    ∃ j, 1/(m:ℝ) ≤ share p k j := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun j _ => h j)
  rw [share_total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div, div_self (by exact_mod_cast NeZero.ne m)] at hs
  exact lt_irrefl _ hs

/-- Every rank above n has a bound from a single sufficiently populated branch. -/
theorem sorted_tail [NeZero m] (p : Spectrum m) (k : Fin (n*m)) :
    scaled p k ≤ √(m:ℝ) * log ((m:ℝ)*n/slot k) := by
  have pm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have pk := slot_pos k
  have endk : slot k ≤ (m:ℝ)*n := by
    rw [mul_comm (m:ℝ), ← Nat.cast_mul]
    exact slot_end k
  have pn : (0:ℝ) < n := pos_of_mul_pos_right (pk.trans_le endk) pm.le
  obtain ⟨j,hj⟩ := populated_branch p k
  have hq : 0 < share p k j := (one_div_pos.mpr pm).trans_le hj
  have hx : (1:ℝ) ≤ slot k * share p k j := by
    rw [share, mul_div_cancel₀ _ pk.ne']
    have v := (div_pos_iff_of_pos_right pk).mp hq
    exact_mod_cast (show 1 ≤ countIn p k j by exact_mod_cast v)
  have hw : slot k * share p k j ≤ (n:ℝ) := by
    rw [share, mul_div_cancel₀ _ pk.ne']
    exact_mod_cast count_le_slots p k j
  let t := log (slot k) + log (share p k j)
  have ht : t ≤ log n := by
    rw [show t = log (slot k*share p k j) by rw [log_mul pk.ne' hq.ne']]
    exact log_le_log (by linarith) hw
  have ht' : 0 ≤ t := by
    unfold t
    rw [← log_mul pk.ne' hq.ne']
    exact log_nonneg hx
  have hW := wave_nonneg (freq_pos n) ht'
    ((mul_le_mul_of_nonneg_left (add_le_add_left ht _) (freq_pos n).le).trans_eq (freq_end n))
  have hmax : wave (frequency n) t ≤ log ((m:ℝ)*n/slot k) := by
    refine (wave_right (freq_pos n) (freq_end n) ht).trans ?_
    have h := log_le_log (one_div_pos.mpr pm) hj
    rw [log_div (mul_pos pm pn).ne' pk.ne', log_mul pm.ne' pn.ne']
    rw [log_div one_ne_zero pm.ne',log_one] at h
    unfold t
    linarith
  have bound := (last_bound p k j hq).trans (mul_le_of_le_one_left (sq_nonneg _) (p.le_one j))
  have h : scaled p k ^ 2 * (1/(m:ℝ)) ≤ wave (frequency n) t ^ 2 :=
    (mul_le_mul_of_nonneg_left hj (sq_nonneg _)).trans bound
  apply (sq_le_sq₀ (scaled_nonneg p k) (mul_nonneg (sqrt_nonneg _) (hW.trans hmax))).mp
  rw [mul_pow,sq_sqrt pm.le]
  rw [← mul_div_assoc, mul_one, div_le_iff₀ pm] at h
  rw [mul_comm (m:ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW hmax _) pm.le)

theorem tail_le_card [NeZero m] (p : Spectrum m) (k : Fin (n*m))
    (hk : (n:ℝ) < slot k) : scaled p k ≤ rankConstant m := by
  have kp := slot_pos k
  have pm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have pm' : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hn := slot_end k
  rw [Nat.cast_mul] at hn
  have hmn : 0 < (m:ℝ)*n := by rw [mul_comm]; linarith
  have hratio : (m:ℝ)*n/slot k ≤ m := by
    rw [div_le_iff₀ kp]
    exact mul_le_mul_of_nonneg_left hk.le pm.le
  have hlog : log ((m:ℝ)*n/slot k) ≤ m :=
    le_trans (log_le_sub_one_of_pos (div_pos hmn kp)) (by linarith)
  have hsq : √(m:ℝ) ≤ m := by nlinarith [sq_sqrt pm.le]
  have hg : (m:ℝ)^2 ≤ ((m:ℝ)+1)^4 := by
    refine le_trans (pow_le_pow_left₀ pm.le (le_add_of_nonneg_right zero_le_one) 2) ?_
    exact pow_le_pow_right₀ (by linarith) (by decide)
  refine (sorted_tail p k).trans ?_
  unfold rankConstant
  linarith only [mul_le_mul_of_nonneg_left hlog (sqrt_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_right hsq pm.le, hg, sq_nonneg (m:ℝ)]

end Borrowing
