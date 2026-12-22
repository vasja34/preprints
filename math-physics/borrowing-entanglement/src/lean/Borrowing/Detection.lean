module

public import Borrowing.Comparison
public import Borrowing.ProductTest
public import Borrowing.Upper

@[expose] public section

/-! Subtract the two drifts and compare with the cost of the matching. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {b : ℝ}

theorem detect_drift (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n)
    (w : Catalyst n) (r p : Spectrum m) :
    b*coefficient b*gap r p*weight b w ≤
    b^2*(b*|mean (branch w p) (test b)-mean (branch w r) (test b)|) + 608*m*weight b w := by
  have hp : 0 < b := by linarith
  have hc := coefficient_pos hb
  have hw : 0 < weight b w := zero_lt_one.trans_le (weight_ge_one hb w.unit)
  let e := fun p : Spectrum m =>
    b^2*(mean (branch w p) (test b)-mean w (test b))-coefficient b*entropy p*weight b w
  have ep : b*|e p| ≤ 304*m*weight b w := product_test hb hn hl w p
  have er : b*|e r| ≤ 304*m*weight b w := product_test hb hn hl w r
  let a := b^2*(mean (branch w p) (test b)-mean (branch w r) (test b))
  have he : coefficient b*(entropy p - entropy r)*weight b w = a + e r - e p := by
    dsimp [a,e]
    ring
  have hv : coefficient b * gap r p * weight b w ≤ |a|+|e r|+|e p| := by
    rw [gap,← abs_of_pos hc,← abs_of_pos hw,← abs_mul,← abs_mul,he]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  unfold a at hv
  rw [abs_mul,abs_of_nonneg (sq_nonneg b)] at hv
  linarith only [mul_le_mul_of_nonneg_left hv hp.le,ep,er]

theorem detect_cost (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n)
    (w : Catalyst n) (r p : Spectrum m) :
    b*coefficient b*gap r p*weight b w ≤
    (b+32)*(b^2*cost w r p)*weight b (branch w r) + 9*(b^2*cost w r p)^2 + 608*m*weight b w := by
  linarith only [detect_drift hb hn hl w r p,
    mul_le_mul_of_nonneg_left (freeze hb w r p) (sq_nonneg b)]

theorem control_weight (hb : 4 ≤ b) (w : Catalyst n) (r : Spectrum m) :
    (b+32)*weight b (branch w r) ≤ (b+32+360*m)*weight b w := by
  have hp : 0 < b := by linarith
  have hw : 0 < weight b w := zero_lt_one.trans_le (weight_ge_one hb w.unit)
  have ha : b*(weight b (branch w r)-weight b w) ≤ 40*m*weight b w :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans (product_square_test hb w r)
  have hv : weight b (branch w r) - weight b w ≤ 10*m*weight b w := by
    rcases le_total (weight b (branch w r)) (weight b w) with h|h
    · exact (sub_nonpos.mpr h).trans (by positivity)
    linarith only [ha,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)]
  linarith only [ha,hv]

end Borrowing
