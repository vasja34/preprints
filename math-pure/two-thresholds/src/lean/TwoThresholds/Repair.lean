module

public import TwoThresholds.Axes

@[expose] public section
noncomputable section
namespace TwoThresholds


def tail (r t : ℝ) := (t+(2*r-1)*min t (1-t))/4

def cap (t : ℝ) := 1/4 - 2/9 * max (3/4-t) 0

theorem gap (r s t : ℝ) :
    tail (1-s) t - tail r t = (1-r-s)*min t (1-t)/2 := by
  unfold tail
  ring

theorem reflect (r t : ℝ) : 1/4 - tail r (1-t) = tail (1-r) t := by
  unfold tail
  rw [show 1-(1-t)=t by ring, min_comm (1-t) t]
  ring

theorem charge (u v a t : ℝ) :
    |a-u| + |t-a-v| = (t-u-v)+2*(max (u-a) 0 + max (a-(t-v)) 0) := by
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem half_window {x y z : ℝ} (p : x+y=1/8) (q : y+z=1/8)
    (r : z+x=1/8) : x=1/16 ∧ y=1/16 ∧ z=1/16 := by
  constructor
  · linarith
  constructor <;> linarith

theorem count_bound (t a low : ℝ) (full : 9*a+low=9/4)
    (bound : 2*(3/4-t) ≤ low) (nn : 0 ≤ low) : a ≤ cap t := by
  unfold cap
  rcases le_total (3/4-t) 0 with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem clip_low (g p : ℝ)
   (hp : max (g-2) 0 / 4 ≤ p) (hb : p ≤ g/6) :
    0 ≤ p ∧ 0 ≤ (g-6*p)/2 ∧ 0 ≤ 1-p-(g-6*p)/2 ∧
    6*p+2*((g-6*p)/2)=g := by
  have left := le_max_left (g-2) 0
  have right := le_max_right (g-2) 0
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem clip_high (p b d : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (h : p+b+d=1) :
    0 ≤ 6*p+2*b ∧ 6*p+2*b ≤ 6 ∧ max (6*p+2*b-2) 0 ≤ 4*p := by
  constructor
  · linarith
  constructor
  · linarith
  · apply max_le <;> linarith

theorem interpolation (z : ℝ) (h : z ≤ 3/16) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ (1-p)*z+p*(3/8)=3/16 := by
  have hz : 0 < 3/8-z := by linarith
  refine ⟨(3/16-z)/(3/8-z), div_nonneg (by linarith) hz.le, ?_, ?_⟩
  · exact (div_le_one hz).mpr (by linarith)
  · have e := div_mul_cancel₀ (3/16-z) hz.ne'
    linarith

theorem common_range (r s : ℝ) (h : r+s ≤ 1) :
    (∃ w : ℝ, r ≤ w ∧ w ≤ 1-s ∧ 2/9 ≤ w ∧ w ≤ 7/9) ↔
      r ≤ 7/9 ∧ s ≤ 7/9 := by
  constructor
  · rintro ⟨w,k,j,t,l⟩
    constructor <;> linarith
  · rintro ⟨k,l⟩
    refine ⟨max r (2/9), le_max_left _ _, ?_, le_max_right _ _, ?_⟩
    · apply max_le <;> linarith
    · apply max_le <;> linarith

theorem median (r : ℝ) : tail r (1/2) - cap (1/2) = (9*r-7)/36 := by
  norm_num [tail,cap,min_def,max_def]
  ring

theorem mix_zero (w t : ℝ) :
    (9*w-2)/5 * tail (7/9) t + (1-(9*w-2)/5)*tail (2/9) t = tail w t := by
  unfold tail
  ring

end TwoThresholds
