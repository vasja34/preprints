module

public import Borrowing.SmoothIncrement

@[expose] public section

/-! Averaging the probe expansion shifts by the entropy. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {a b u C : ℝ} {f g : ℝ → ℝ}

theorem smooth_atom (hf : PhaseProbe f g C) (hb : 4 ≤ b) (hn : 0 < n)
    (hl : b^2 = log n) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    b*|a^2*u*(b^2*(f (phase b (info a + -log u))-f (phase b (info a))) -
       π*(-log u)*g (phase b (info a)))| ≤ C*(64*a^2+192/n) := by
  have hi := info_nonneg hu hu'
  have he := smooth_increment hf hb hn hl (sq_nonneg a) hi
  have hc : 0 ≤ C := zero_le_one.trans hf.large
  rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) hu)]
  unfold info
  rw [div_eq_mul_inv] at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he hu,
    mul_le_mul_of_nonneg_left (info_square hu hu') (mul_nonneg hc (sq_nonneg a)),
    mul_le_mul_of_nonneg_left (info_weight hu hu') (mul_nonneg hc (sq_nonneg a)),
    mul_le_mul_of_nonneg_left (info_weight hu hu') (show 0 ≤ C*(n:ℝ)⁻¹ by positivity)]

theorem smooth_product (hf : PhaseProbe f g C) (hb : 4 ≤ b) (hn : 0 < n)
    (hl : b^2 = log n) (w : Catalyst n) (p : Spectrum m) :
    b*|b^2*(mean (branch w p) (f ∘ phase b)-mean w (f ∘ phase b)) -
    π*entropy p*mean w (g ∘ phase b)| ≤ 256*m*C := by
  have hp : 0 < b := by linarith
  have he : (n:ℝ)*(192/n) = 192 := by field_simp
  have hd : b^2*(mean (branch w p) (f ∘ phase b)-mean w (f ∘ phase b)) -
      π*entropy p*mean w (g ∘ phase b) =
      ∑ i, ∑ j, w i^2 * p j *
      (b^2 * (f (phase b (info (w i)+ -log (p j)))-f (phase b (info (w i)))) -
        π*(-log (p j))*g (phase b (info (w i)))) := by
    rw [mean_diff]
    unfold mean
    simp only [entropy,mul_sum,sum_mul,← sum_sub_distrib,Function.comp_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [hd]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
  rw [mul_sum]
  refine (sum_le_sum (g:=fun i => ∑ _ : Fin m, C*(64*w i^2+192/n)) fun i _ => ?_).trans ?_
  · apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
    rw [mul_sum]
    exact sum_le_sum fun j _ => smooth_atom hf hb hn hl (p.nonneg j) (p.le_one j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_add_distrib,he,w.unit]
  exact le_of_eq (by ring)

theorem smooth_difference (hf : PhaseProbe f g C) (hb : 4 ≤ b) (hn : 0 < n)
    (hl : b^2 = log n) (w : Catalyst n) (r p : Spectrum m) :
    b*|b^2*(mean (branch w p) (f ∘ phase b)-mean (branch w r) (f ∘ phase b)) -
    signedRate r p*mean w (g ∘ phase b)| ≤ 512*m*C := by
  have h1 := smooth_product hf hb hn hl w p
  have h2 := smooth_product hf hb hn hl w r
  have hmul (x : ℝ) : b*|x| = |b*x| := by rw [abs_mul,abs_of_pos (by linarith : 0 < b)]
  rw [hmul] at h1 h2 ⊢
  unfold signedRate
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]

end Borrowing
