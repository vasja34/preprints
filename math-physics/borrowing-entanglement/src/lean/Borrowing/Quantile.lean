module

public import Borrowing.Return

@[expose] public section

/-! A simultaneous estimate at all sorted positions, before normalization. -/
noncomputable section
namespace Borrowing
open Real Finset

variable {m n : ℕ}

/-- A uniform numerical bound at fixed alphabet size. -/
def rankConstant (m : ℕ) : ℝ := 5000*((m:ℝ)+1)^4

theorem rank_constant_pos (m : ℕ) : 0 < rankConstant m := by
  unfold rankConstant
  positivity

theorem predicted_total (p : Spectrum m) (W c : ℝ) :
    ∑ j, p j * prediction W c (-log (p j)) = prediction W c (entropy p) := by
  unfold prediction entropy
  simp only [mul_sub,sum_sub_distrib, ← sum_mul, p.unit, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem predicted_error (p : Spectrum m) (k : Fin (n*m)) (hk : slot k ≤ n) :
    |scaled p k ^ 2 - prediction (wave (frequency n) (log (slot k)))
      (slope (frequency n) (log (slot k))) (entropy p)| ≤ 600*((m:ℝ)+1)^3 := by
  let K := (m:ℝ)+1
  let a := frequency n
  let W := wave a (log (slot k))
  let c := slope a (log (slot k))
  let B := prediction W c (entropy p)
  let E := scaled p k^2
  have hK : 1 ≤ K := by simp [K]
  have hH : entropy p ≤ K := (entropy_le_card p).trans (le_add_of_nonneg_right zero_le_one)
  have hW : 0 ≤ W := wave_nonneg (freq_pos n) (log_nonneg (slot_one k))
    (argument_le (slot_pos k) hk)
  have hc : (m:ℝ)*K^2 ≤ K^3 := by
    rw [show K^3 = K*K^2 by ring]
    exact mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ K by unfold K; linarith) (sq_nonneg K)
  change |E-B| ≤ 600*K^3
  rcases le_total E B with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hh := sum_le_sum (s:=univ) fun j _ =>
      lower_share (freq_pos n) (slot_one k) hW (p.nonneg j) (p.le_one j)
        (share_nonneg p k j) (share_le p k j) hK (entropy_nonneg p) hH (sq_nonneg _) h
        (next_bound p k j hk)
    rw [predicted_total, sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, ← mul_sum,
      sum_sub_distrib, share_total, p.unit,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    change B ≤ E*1 + (m:ℝ)*(600*K^2)+8*W*(1-1) at hh
    linarith only [hh,hc]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hh := sum_le_sum (s:=univ) fun j _ =>
      upper_share (freq_pos n) hW (p.nonneg j) (p.le_one j)
        (share_nonneg p k j) (share_le p k j) hK (entropy_nonneg p) hH h (last_bound p k j)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, predicted_total,
      sum_const, ← mul_sum, sum_sub_distrib, ← sum_mul, share_total, p.unit,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hh
    simp only [div_eq_mul_inv, ← sum_mul, p.unit] at hh
    change E*1 ≤ B + (m:ℝ)*(300*K^2)+8*W*(1-1)+1*(4:ℝ)⁻¹*(E-B) at hh
    have hk' : 0 < K := by linarith
    linarith only [hh,hc, show 0 ≤ K^3 by positivity]

theorem root_error {z W c H K : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ W) (hc : |c| ≤ 1)
    (hh : 0 ≤ H) (hh' : H ≤ K) (hk : 1 ≤ K)
    (hb : |z^2 - prediction W c H| ≤ 600*K^3) :
    |z-W+H*c| * (1+W) ≤ 5000*K^4 := by
  have hp : 0 ≤ K := by linarith
  have hl : K ≤ K^2 := by nlinarith
  have hm : K^2 ≤ K^3 := pow_le_pow_right₀ hk (by decide)
  have hn : K^3 ≤ K^4 := pow_le_pow_right₀ hk (by decide)
  have hc' : |H*c| ≤ K := by
    rw [abs_mul, abs_of_nonneg hh]
    exact (mul_le_of_le_one_right hh hc).trans hh'
  have hc2 : (H*c)^2 ≤ K^2 := sq_le_sq.mpr (hc'.trans (le_abs_self _))
  have hx : |z-W+H*c| * |z+W-H*c| ≤ 601*K^3 := by
    rw [← abs_mul, show (z-W+H*c)*(z+W-H*c) = z^2-prediction W c H-(H*c)^2 by
      unfold prediction; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg (H*c))]
    linarith
  have hy : |z-W+H*c| ≤ 602*K^3 := by
    by_cases h : 1 ≤ |z+W-H*c|
    · linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (z-W+H*c)),hx,hm,sq_nonneg K]
    have ht : z+W-H*c ≤ 1 := (le_abs_self _).trans (le_of_not_ge h)
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp hc']
  have hw' : W ≤ |z+W-H*c|+K := by linarith [le_abs_self (z+W-H*c),abs_le.mp hc']
  linarith only [mul_le_mul_of_nonneg_left hw' (abs_nonneg (z-W+H*c)), hx, hy,
    mul_le_mul_of_nonneg_right hy hp, hn, show 0 ≤ K^4 by positivity]

/-- The sorted position estimate on the full closed simplex, for every inner rank. -/
theorem sorted_position (p : Spectrum m) (k : Fin (n*m)) (hk : slot k ≤ n) :
    let a := frequency n
    let t := log (slot k)
    |scaled p k - wave a t + entropy p * slope a t| ≤ rankConstant m / (1+wave a t) := by
  have hw := wave_nonneg (freq_pos n) (log_nonneg (slot_one k)) (argument_le (slot_pos k) hk)
  dsimp only
  apply (le_div_iff₀ (by positivity)).mpr
  exact root_error (scaled_nonneg p k) hw (slope_bound _ _) (entropy_nonneg p)
    ((entropy_le_card p).trans (le_add_of_nonneg_right zero_le_one)) (by simp)
    (predicted_error p k hk)

end Borrowing
