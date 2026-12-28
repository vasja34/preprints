module

public import Survival.Widths
public import Survival.Profiles

@[expose] public section
noncomputable section
namespace Survival

open Finset

theorem perturb_cube {z t d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (sign : |t| = 1) (small : |z| ≤ d) :
    |(1-d)*t+z| ≤ 1 ∧ |(1-d)*t+z-t| ≤ 2*d := by
  have m := abs_add_le ((1-d)*t) z
  rw [abs_mul,sign,abs_of_nonneg (by linarith : 0 ≤ 1-d)] at m
  have r := abs_add_le (-d*t) z
  rw [abs_mul,sign,abs_neg,abs_of_nonneg hd] at r
  rw [show (1-d)*t+z-t = -d*t+z by ring]
  constructor <;> linarith

theorem sign_miss {s y : ℝ} (hs : s = 1 ∨ s = -1) (hy : |y| ≤ 1) :
    |s-y| = 1-s*y := by
  rw [abs_le] at hy
  rcases hs with h|h
  · rw [h,abs_of_nonneg (by linarith : 0 ≤ 1-y)]
    ring
  · rw [h,abs_of_nonpos (by linarith : -1-y ≤ 0)]
    ring

theorem miss_lower {z y s d : ℝ} (hs : s = 1 ∨ s = -1) (hy : |y| ≤ 1)
    (hz : |z-s| ≤ 2*d) : 1-s*y-2*d ≤ |z-y| := by
  have a := abs_sub_le s z y
  rw [sign_miss hs hy,abs_sub_comm s z] at a
  linarith

theorem normalized_loss {L d overlap total : ℝ} (pos : 0 < L)
    (h : L-overlap-L*(2*d) ≤ total) (small : overlap ≤ L*d) :
    1-3*d ≤ total/L := by
  rw [le_div_iff₀ pos]
  linarith

theorem sum_losses {ι : Type*} [Fintype ι] (z y s : ι → ℝ) (d : ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hy : ∀ i, |y i| ≤ 1)
    (hz : ∀ i, |z i-s i| ≤ 2*d) :
    (Fintype.card ι:ℝ) - (∑ i, s i*y i) - (Fintype.card ι:ℝ)*(2*d) ≤
      ∑ i, |z i-y i| := by
  have h := Finset.sum_le_sum (s := univ)
    (fun i _ => miss_lower (hs i) (hy i) (hz i))
  simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] using h

theorem ratio_log_bound {a w : ℝ} (le : a ≤ 3*w/2) :
    a-4*w ≤ -5*w/2 := by linarith

theorem norm_price {L r b : ℝ} (hl : 0 < L)
    (le : r ≤ L*b) : r/L ≤ b := by
  rw [div_le_iff₀ hl]
  linarith

theorem transfer_error {ι : Type*} [Fintype ι]
    (z y err : ι → ℝ) {weight image noise : ℝ}
    (localError : ∀ i, weight * |z i - y i| ≤ |err i|)
    (sumError : (∑ i, |err i|) ≤ image+noise) :
    weight * (∑ i, |z i-y i|)-noise ≤ image := by
  rw [mul_sum]
  have h := sum_le_sum (s := univ) fun i _ => localError i
  linarith

theorem group_loss {ι : Type*} [Fintype ι] (z s : ι → ℝ) (a : ℝ)
    (hs : ∀ i, a*s i = 1 ∨ a*s i = -1) (hz : ∀ i, |z i| ≤ 1)
    (good : a * (∑ i, s i*z i) = |∑ i, s i*z i|) :
    ∑ i, |a*s i - z i| = (Fintype.card ι:ℝ) - |∑ i, s i*z i| := by
  simp_rw [fun i => sign_miss (hs i) (hz i),mul_assoc]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
      ← mul_sum, good]

theorem moment_gain {A expected fourth : ℝ}
    (a : 0 < A) (bound : fourth ≤ 3*A^2)
    (holder : A^3 ≤ expected^2*fourth) :
    A/3 ≤ expected^2 := by
  have h := holder.trans (mul_le_mul_of_nonneg_left bound (sq_nonneg expected))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos a)
  linarith

theorem randomized_choice {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    1/(1+c)*(1-c*t)+(1-1/(1+c))*t = 1/(1+c) := by
  have nz : 1+c ≠ 0 := by linarith
  field_simp
  ring

theorem coordinate_ceiling {L n e : ℝ} (h : 0 < L) (le : e ≤ 1-n/L) :
    n ≤ L*(1-e) := by
  have h' : n/L ≤ 1-e := by linarith
  rw [div_le_iff₀ h] at h'
  linarith

theorem success_part {k good bad : ℝ} (ok : 0 ≤ good) (le : k ≤ 1)
    (bound : bad ≤ 1-good) : k*good ≤ 1-bad := by
  nlinarith


end Survival
