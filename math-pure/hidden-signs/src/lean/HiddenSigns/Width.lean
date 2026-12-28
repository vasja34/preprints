module

public import HiddenSigns.Recovery
public import HiddenSigns.Powers

@[expose] public section
noncomputable section
namespace HiddenSigns


def upperGap (m : ℕ) := 4/9 * rate m

theorem rate_pos (m : ℕ) : 0 < rate m := by unfold rate; positivity
theorem offset_pos (m : ℕ) : 0 < offset m := by unfold offset; positivity

theorem rate_limit {n m : ℕ} (h : n ≤ m) : rate m ≤ rate n :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem offset_limit {n m : ℕ} (h : n ≤ m) : offset m ≤ offset n :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem factor_jump (m : ℕ) : upperGap (m+1) = rate m/3 := by
  unfold upperGap rate
  rw [pow_succ]
  ring

theorem bip_floor (m : ℕ) (h : 2 ≤ m) : 8/21 * rate m ≤ leftGap m := by
  have j := offset_limit h
  norm_num [offset] at j
  unfold leftGap
  rw [le_div_iff₀ (by linarith [offset_pos m])]
  unfold offset
  linarith [mul_le_mul_of_nonneg_right j (rate_pos m).le]

theorem two_choices (m : ℕ) (h : 2 ≤ m) (e : ℝ) (a : leftGap m ≤ e) :
    upperGap (m+1) + rate (m+1)/100 < e := by
  rw [factor_jump]
  linarith [rate_limit (Nat.le_succ m),rate_pos m,bip_floor m h]

theorem separation (m : ℕ) (h : 4 ≤ m) : 81*offset m ≤ rate m := by
  induction m, h using Nat.le_induction with
  | base => norm_num [offset,rate]
  | succ m _ ih =>
    have t := rate_pos m
    unfold rate at t
    unfold offset rate at *
    rw [pow_succ,pow_succ]
    linarith

theorem all_window (m : ℕ) (h : 4 ≤ m) :
    upperGap (m+1) + rate (m+1)/100 < allGap m := by
  have r : rate m ≤ 81/256 := by
    apply (rate_limit h).trans
    norm_num [rate]
  have a := rate_pos m
  have b := offset_pos m
  have d := separation m h
  have u : rate (m+1) = rate m * (3/4) := by unfold rate; rw [pow_succ]
  rw [factor_jump,u]
  unfold allGap
  rw [lt_div_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left r a.le, mul_pos a b]

theorem exclude_earlier (m n : ℕ) (hm : 2 ≤ m) (mn : m ≤ n)
    (e : ℝ) (t : e < 8/21 * rate n) : e < leftGap m := by
  linarith [rate_limit mn, bip_floor m hm]

theorem removal (s t r : ℝ) (lo : -1 ≤ t) (hi : s ≤ 1) (d : 0 ≤ r) :
    s - ((1-r)*s + r*t) ≤ 2*r := by
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub hi lo) d]

end HiddenSigns
