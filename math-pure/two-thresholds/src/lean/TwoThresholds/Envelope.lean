module

public import TwoThresholds.Repair

@[expose] public section
noncomputable section
namespace TwoThresholds


theorem lower_piece (w t : ℝ) (h : t ≤ 1/2) :
    tail w t - cap t = ((9*w-4)*t-3/2)/18 := by
  unfold tail cap
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem middle_piece (w t : ℝ) (h : 1/2 ≤ t) (k : t ≤ 3/4) :
    tail w t - cap t = ((9*w-6)-(9*w-5)*t)/18 := by
  unfold tail cap
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem upper_piece (w t : ℝ) (h : 3/4 ≤ t) :
    tail w t - cap t = -(1-w)*(1-t)/2 := by
  unfold tail cap
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem unit_threshold (w : ℝ) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → tail w t ≤ cap t) ↔ w ≤ 7/9 := by
  constructor
  · intro bound
    linarith [bound (1/2) (by norm_num) (by norm_num),median w]
  · intro bound t lo hi
    apply sub_nonpos.mp
    rcases le_total t (1/2) with h|h
    · rw [lower_piece w t h]
      nlinarith [mul_le_mul_of_nonneg_right bound lo]
    rcases le_total t (3/4) with k|k
    · rw [middle_piece w t h k]
      nlinarith [mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hi)]
    rw [upper_piece w t k]
    have p : w ≤ 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr hi)]

def left_break (w : ℝ) := (3/2)/(9*w-4)
def right_break (w : ℝ) := (9*w-6)/(9*w-5)

theorem breaks (w : ℝ) (h : 7/9 ≤ w) (u : w ≤ 1) :
    3/10 ≤ left_break w ∧ left_break w ≤ 1/2 ∧
    1/2 ≤ right_break w ∧ right_break w ≤ 3/4 := by
  have p : 0 < 9*w-4 := by linarith
  have q : 0 < 9*w-5 := by linarith
  unfold left_break right_break
  rw [le_div_iff₀ p,div_le_iff₀ p,le_div_iff₀ q,div_le_iff₀ q]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem six_mass (w : ℝ) (h : 7/9 ≤ w) :
    left_break w * ((9*w-4)/8) = 3/16 := by
  have p : 0 < 9*w-4 := by linarith
  rw [left_break, ← mul_div_assoc, div_mul_cancel₀ _ p.ne']
  norm_num

theorem dark_mass (w : ℝ) (h : 7/9 ≤ w) :
    (1-right_break w)*((9*w-5)/4)=1/4 := by
  have p : 0 < 9*w-5 := by linarith
  rw [right_break, ← mul_div_assoc, sub_mul, one_mul, div_mul_cancel₀ _ p.ne']
  ring

theorem chances (w : ℝ) (h : 7/9 ≤ w) (u : w ≤ 1) :
    0 ≤ (9*w-4)/8 ∧ (9*w-4)/8 ≤ 1 ∧ 0 ≤ (9*w-5)/4 ∧ (9*w-5)/4 ≤ 1 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem rates (w : ℝ) :
    (2+4*((9*w-4)/8))/9=w/2 ∧ 2*(1-(9*w-5)/4)/9=(1-w)/2 := by
  constructor <;> ring

theorem active_window (w t : ℝ) (h : 7/9 < w) (u : w ≤ 1)
    (k : t ≤ 1) :
    cap t < tail w t ↔ left_break w < t ∧ t < right_break w := by
  obtain ⟨_, hp, hq, hk⟩ := breaks w h.le u
  have p : 0 < 9*w-4 := by linarith
  have q : 0 < 9*w-5 := by linarith
  have lt : 1/2 < right_break w := by rw [right_break, lt_div_iff₀ q]; linarith
  rw [← sub_pos]
  rcases le_total t (1/2) with b|b
  · rw [lower_piece w t b, and_iff_left (b.trans_lt lt), left_break,
        div_lt_iff₀ p]
    constructor <;> intro a <;> linarith
  rcases le_total t (3/4) with c|c
  · have t1 : left_break w < t := by rw [left_break,div_lt_iff₀ p]; nlinarith
    rw [middle_piece w t b c, and_iff_right t1, right_break, lt_div_iff₀ q]
    constructor <;> intro a <;> linarith
  rw [upper_piece w t c]
  have k1 := mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr k)
  constructor
  · intro a; exfalso; nlinarith
  · intro a; linarith [a.2]

theorem clipped_minimum (x u v z : ℝ) (range : u ≤ v) (feasible : x ≤ z) :
    max (u-min u z) 0 + max (min u z-v) 0 = max (u-z) 0 ∧
    max (u-z) 0 ≤ max (u-x) 0 + max (x-v) 0 := by
  have small := (min_le_left u z).trans range
  rw [max_eq_right (sub_nonpos.mpr small),add_zero]
  constructor
  · rcases le_total u z with h|h
    · rw [min_eq_left h,sub_self,max_self,max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h]
  · exact (max_le_max_right 0 (sub_le_sub_left feasible u)).trans
      (le_add_of_nonneg_right (le_max_right _ _))

theorem schedule_integrals (w : ℝ) (h : 7/9 ≤ w) (u : w ≤ 1) :
    left_break w*(w/2) = cap (left_break w) ∧
    cap (right_break w)+(1-right_break w)*((1-w)/2)=1/4 := by
  have p : 0 < 9*w-4 := by linarith
  have q : 0 < 9*w-5 := by linarith
  have a : left_break w ≤ 1/2 := (div_le_iff₀ p).mpr (by linarith)
  have b : 1/2 ≤ right_break w := (le_div_iff₀ q).mpr (by linarith)
  constructor
  · have z := six_mass w h
    unfold cap
    rw [max_eq_left (by linarith)]
    linarith
  · have z := dark_mass w h
    have p' : right_break w ≤ 3/4 := (div_le_iff₀ q).mpr (by linarith)
    unfold cap
    rw [max_eq_left (by linarith)]
    linarith

end TwoThresholds
