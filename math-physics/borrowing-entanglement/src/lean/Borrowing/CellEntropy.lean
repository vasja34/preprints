module

public import Borrowing.ScaledRank
public import Borrowing.HarmonicUpper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Expected separation of information and log rank is at most one plus log harmonic mass. -/
noncomputable section
namespace Borrowing
open Real Set MeasureTheory Finset
variable {n : ℕ}

theorem ordered_slot (w : Catalyst n) (hw : Antitone w) (i : Fin n) :
    slot i * w i^2 ≤ 1 := by
  have he := sum_le_sum (s:=Finset.Iic i) (f:=fun _ => w i^2) (g:=fun j => w j^2)
    fun j hj => pow_le_pow_left₀ (w.nonneg _) (hw (Finset.mem_Iic.mp hj)) 2
  have ht := he.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  rw [sum_const,Fin.card_Iic,nsmul_eq_mul,Nat.cast_add_one,w.unit] at ht
  exact ht

theorem slot_information (w : Catalyst n) (hw : Antitone w) (i : Fin n) (hi : w i ≠ 0) :
    log (slot i) ≤ info (w i) := by
  have hs := slot_pos i
  have hm := sq_pos_of_ne_zero hi
  have ht := log_nonpos (mul_pos hs hm).le (ordered_slot w hw i)
  rw [log_mul hs.ne' hm.ne'] at ht
  unfold info
  linarith

theorem weighted_slots (w : Catalyst n) :
    ∑ i, w i^2*(info (w i)-log (slot i)+1) ≤ 1+log (1+log n) := by
  let H := 1+log n
  have hh : 0 < H := add_pos_of_pos_of_nonneg zero_lt_one (log_natCast_nonneg _)
  have ha (i : Fin n) : w i^2*(info (w i)-log (slot i)+1) ≤
      w i^2*log H + (1/slot i)*H⁻¹ := by
    have hp := slot_pos i
    have he := log_product_bound (mul_pos hp hh) (sq_nonneg (w i))
    rw [log_mul hp.ne' hh.ne',one_div,mul_inv] at he
    rw [one_div,info]
    linarith
  apply (sum_le_sum fun i _ => ha i).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,w.unit,one_mul]
  have hs : ∑ i : Fin n, 1/slot i ≤ H := by
    simpa only [← Fin.sum_univ_eq_sum_range,rankX,slot,H] using harmonic_upper n
  have he := mul_le_mul_of_nonneg_right hs (inv_pos.mpr hh).le
  rw [mul_inv_cancel₀ hh.ne'] at he
  exact (add_le_add_right he _).trans_eq (add_comm _ _)

theorem integrable_cell_log (i : ℕ) : IntegrableOn log (rankCell i) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (show (i:ℝ) ≤ i+1 by linarith)).mp
    intervalIntegral.intervalIntegrable_log'

theorem mean_cell_log (i : Fin n) :
    log (slot i)-1 ≤ ∫ t in rankCell i, log t := by
  unfold rankCell slot
  rw [← intervalIntegral.integral_of_le (by linarith : (i.val:ℝ) ≤ i.val+1),integral_log]
  by_cases h : i.val = 0
  · simp [h]
  have ht := log_le_log (by positivity : 0 < (i.val:ℝ))
    (show (i.val:ℝ) ≤ i.val+1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) i.val)]

end Borrowing
