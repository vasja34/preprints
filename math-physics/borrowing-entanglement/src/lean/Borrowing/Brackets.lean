module

public import Borrowing.Counts

@[expose] public section

/-! Pointwise inequalities forced by the first k selected labels. -/
noncomputable section
namespace Borrowing
open Real Finset

variable {n m : ℕ}

def slot (i : Fin n) : ℝ := (i.val:ℝ)+1

theorem slot_one (i : Fin n) : 1 ≤ slot i := by simp [slot]
theorem slot_pos (i : Fin n) : 0 < slot i := zero_lt_one.trans_le (slot_one i)
theorem slot_end (i : Fin n) : slot i ≤ n := by unfold slot; exact_mod_cast i.isLt

def share (p : Spectrum m) (k : Fin (n*m)) (j : Fin m) : ℝ := countIn p k j / slot k

def scaled (p : Spectrum m) (k : Fin (n*m)) : ℝ := √(slot k) * sorted (mixture n p) k

theorem scaled_nonneg (p : Spectrum m) (k : Fin (n*m)) : 0 ≤ scaled p k :=
  mul_nonneg (sqrt_nonneg _) (mixture_nonneg _ _)

theorem share_nonneg (p : Spectrum m) (k : Fin (n*m)) (j : Fin m) :
    0 ≤ share p k j := div_nonneg (Nat.cast_nonneg _) (slot_pos k).le

theorem share_le (p : Spectrum m) (k : Fin (n*m)) (j : Fin m) :
    share p k j ≤ 1 := by
  rw [share,div_le_one (slot_pos _),slot]
  exact_mod_cast count_le p k j

theorem share_total (p : Spectrum m) (k : Fin (n*m)) :
    ∑ j, share p k j = 1 := by
  simp only [share, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, count_sum]
  rw [Nat.cast_add_one]
  exact mul_inv_cancel₀ (slot_pos k).ne'

theorem last_bound (p : Spectrum m) (k : Fin (n*m)) (j : Fin m)
    (hq : 0 < share p k j) :
    scaled p k ^ 2 * share p k j ≤
      p j * wave (frequency n) (log (slot k) + log (share p k j)) ^ 2 := by
  have hk := slot_pos k
  have hp : (0:ℝ) < countIn p k j := (div_pos_iff_of_pos_right hk).mp hq
  have hn : 0 < countIn p k j := by exact_mod_cast hp
  have h := pow_le_pow_left₀ (show 0 ≤ sorted (mixture n p) k from mixture_nonneg _ _)
    (last_selected p k j hn) 2
  rw [mul_pow, sample, div_pow, sq_sqrt hp.le, sq_sqrt (p.nonneg j)] at h
  rw [← log_mul hk.ne' hq.ne', share, mul_div_cancel₀ _ hk.ne', scaled, mul_pow, sq_sqrt hk.le]
  field_simp
  field_simp at h
  linarith only [h]

/-- A point large enough to be outside the selected prefix and away from a tiny logarithm. -/
def testShare (p q k : ℝ) := max (p/4) (min 1 (q+1/k))

theorem test_share_bounds {p q k : ℝ} (h : p ≤ 1)
    (hq : 0 ≤ q) (h' : q ≤ 1) (hk : 1 ≤ k) :
    0 < testShare p q k ∧ testShare p q k ≤ 1 ∧ q ≤ testShare p q k ∧
    1 ≤ k*testShare p q k := by
  have kp : 0 < k := by linarith
  have h1 : 1/k ≤ 1 := (div_le_one kp).mpr hk
  have hh : 1/k ≤ testShare p q k :=
    le_trans (le_min h1 (le_add_of_nonneg_left hq)) (le_max_right _ _)
  refine ⟨lt_of_lt_of_le (by positivity) hh, max_le (by linarith) (min_le_left _ _),
    le_trans (le_min h' (le_add_of_nonneg_right (by positivity))) (le_max_right _ _), ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ kp).mp hh

theorem next_position (p : Spectrum m) (k : Fin (n*m)) (j : Fin m)
    (hk : slot k ≤ n) :
    sample (frequency n) (slot k * testShare (p j) (share p k j) (slot k)) * √(p j)
      ≤ sorted (mixture n p) k := by
  have kp := slot_pos k
  have hv := test_share_bounds (p.le_one j) (share_nonneg p k j)
    (share_le p k j) (slot_one k)
  have hkv : slot k * testShare (p j) (share p k j) (slot k) ≤ n :=
    le_trans (mul_le_of_le_one_right kp.le hv.2.1) hk
  rcases (count_le p k j).eq_or_lt with he|hlt
  · have h : share p k j = 1 := by rw [share,he,Nat.cast_add_one]; exact div_self kp.ne'
    rw [le_antisymm hv.2.1 (h.ge.trans hv.2.2.1), mul_one]
    exact full_branch p k j he
  · have c : (countIn p k j:ℝ)+1 ≤ slot k := by
      unfold slot
      exact_mod_cast hlt
    have hcn : countIn p k j < n := by exact_mod_cast (c.trans hk)
    have w : (countIn p k j:ℝ)+1 ≤ slot k * testShare (p j) (share p k j) (slot k) := by
      rw [mul_comm, ← div_le_iff₀ kp]
      apply le_trans _ (le_max_right _ _)
      exact le_min ((div_le_one kp).mpr c) (by rw [add_div, share])
    refine le_trans ?_ (next_unselected p k j hcn)
    exact mul_le_mul_of_nonneg_right
      (sample_antitone (freq_pos _) (by simp) w
        (argument_le (mul_pos kp hv.1) hkv)) (sqrt_nonneg _)

theorem next_bound (p : Spectrum m) (k : Fin (n*m)) (j : Fin m)
    (hk : slot k ≤ n) :
    let v := testShare (p j) (share p k j) (slot k)
    p j * wave (frequency n) (log (slot k) + log v) ^ 2 ≤ scaled p k ^ 2 * v := by
  let v := testShare (p j) (share p k j) (slot k)
  have kp := slot_pos k
  have hv := test_share_bounds (p.le_one j) (share_nonneg p k j)
    (share_le p k j) (slot_one k)
  have hkv : slot k * v ≤ n := le_trans (mul_le_of_le_one_right kp.le hv.2.1) hk
  have h := pow_le_pow_left₀ (mul_nonneg (sample_nonneg hv.2.2.2 hkv) (sqrt_nonneg _))
    (next_position p k j hk) 2
  have hpos : 0 < v := hv.1
  have hmul := mul_pos kp hpos
  rw [mul_pow, sample, div_pow, sq_sqrt hmul.le, sq_sqrt (p.nonneg j), log_mul kp.ne' hpos.ne'] at h
  dsimp only
  rw [scaled, mul_pow, sq_sqrt kp.le]
  field_simp at h
  unfold v at h
  linarith only [h]

end Borrowing
