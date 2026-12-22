module

public import Borrowing.Shares

@[expose] public section

/-! Recover the other direction using the next position and the capped test share. -/
noncomputable section
namespace Borrowing
open Real Finset

variable {a p q t E W H K k : ℝ}

/-- Inflate very small test fractions only when their entire cost fits in the error. -/
theorem return_error (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hk : 1 ≤ k) (hW : 0 ≤ W) (hw : W ≤ log k+2)
    (hK : 1 ≤ K) (hH : 0 ≤ H) (hH' : H ≤ K)
    (he0 : 0 ≤ E) (he : E ≤ W^2+2*W*H)
    (hv : W*(p-testShare p q k) ≤ 2*p*(-log p+3)+2*H*testShare p q k) :
    E*testShare p q k ≤ E*q+100*K^2 ∧
      W*|testShare p q k-p| ≤ 40*K+W*(q-p) := by
  obtain ⟨h₁,h₂⟩ := rank_rounding hk hW hw
  obtain ⟨_, bv, qv, _⟩ := test_share_bounds hp' hq hq' hk
  have hm : W*(p-testShare p q k) ≤ 10*K := by
    linarith only [hv, info_weight hp hp', hp', hK,
      mul_le_of_le_one_right hH bv, hH']
  have hqv : E*testShare p q k ≤ E*q+100*K^2 ∧ W*(p-q) ≤ 20*K := by
    rcases max_choice (p/4) (min 1 (q+1/k)) with h|h
    · change testShare p q k = p/4 at h
      rw [h] at hv hm ⊢
      constructor
      · exact (inflated_bound hp hp' hW hK hH hH' he hv).trans
          (le_add_of_nonneg_left (mul_nonneg he0 hq))
      · linarith only [hm, mul_nonneg hW hq, mul_nonneg hW hp]
    · change testShare p q k = min 1 (q+1/k) at h
      have h0 : testShare p q k ≤ q+1/k := h.le.trans (min_le_right _ _)
      have hk' := zero_lt_one.trans_le hk
      have hK' : K ≤ K^2 := by nlinarith
      constructor
      · linarith only [mul_le_mul_of_nonneg_left h0 he0, mul_le_mul_of_nonneg_right he
          (by positivity : 0 ≤ 1/k), mul_le_mul_of_nonneg_right h₁ hH,h₂,hH',hK,hK']
      · linarith only [hm,mul_le_mul_of_nonneg_left h0 hW,h₁,hK]
  refine ⟨hqv.1, ?_⟩
  rcases le_total (testShare p q k) p with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hqv.2,mul_le_mul_of_nonneg_left qv hW]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hq' : testShare p q k ≤ q+1/k := by
      rcases max_choice (p/4) (min 1 (q+1/k)) with h'|h'
      · change testShare p q k = p/4 at h'
        have hh : 0 < 1/k := by have : 0 < k := by linarith
                                positivity
        linarith
      · exact h'.le.trans (min_le_right _ _)
    linarith only [h₁,hK,mul_le_mul_of_nonneg_left hq' hW]

theorem lower_share (ha : 0 < a) (hk : 1 ≤ k) (hW : 0 ≤ wave a (log k))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hK : 1 ≤ K) (hH : 0 ≤ H) (hH' : H ≤ K) (he0 : 0 ≤ E)
    (he : E ≤ prediction (wave a (log k)) (slope a (log k)) H)
    (hb : p*wave a (log k+log (testShare p q k))^2 ≤ E*testShare p q k) :
    p*prediction (wave a (log k)) (slope a (log k)) (-log p) ≤
      E*q + 600*K^2+8*wave a (log k)*(q-p) := by
  have h := test_share_bounds hp' hq hq' hk
  have hcut : p/4 ≤ testShare p q k := le_max_left _ _
  have hpred := he.trans (prediction_bounds hW (slope_bound _ _) hH).2
  have hcoarse := coarse_return ha hW hp hp' h.2.1 hcut hb hpred hH
  obtain ⟨hcost,habs⟩ := return_error hp hp' hq hq' hk hW
    (wave_left ha (log_nonneg hk)) hK hH hH' he0 hpred hcoarse
  have hs := (abs_le.mp (weighted_shift ha hW hp hp' h.1 h.2.1 hcut)).1
  have hl : K ≤ K^2 := by nlinarith
  linarith only [hb,hcost,habs,hs,hK,hl]

end Borrowing
