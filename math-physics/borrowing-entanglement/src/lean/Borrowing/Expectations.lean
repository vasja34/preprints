module

public import Borrowing.Clipping

@[expose] public section

/-! A size-biased law. Its test sums do not depend on the ordering. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {a b : ℝ}

def info (a : ℝ) := -log (a^2)
def mean (u : Fin n → ℝ) (f : ℝ → ℝ) := ∑ i, u i ^ 2 * f (info (u i))
def weight (b : ℝ) (u : Fin n → ℝ) := mean u (fun x => secant b x ^ 2)

theorem info_pos {u : Fin n → ℝ} (hu : ∑ i, u i^2 = 1) (i : Fin n) :
    0 ≤ info (u i) := by
  apply info_nonneg (sq_nonneg _)
  exact (single_le_sum (f:=fun j => u j^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq hu

theorem weight_identity (hb : 4 ≤ b) {u : Fin n → ℝ} (hu : ∑ i, u i^2 = 1) :
    weight b u = 1 + mean u (fun x => test b x ^ 2) := by
  unfold weight mean
  have h : ∀ i, u i^2 * secant b (info (u i))^2 =
      u i^2 + u i^2 * test b (info (u i))^2 := fun i => by
    rw [secant_identity hb (info_pos hu i),mul_add,mul_one]
  simp only [h,sum_add_distrib,hu]

theorem weight_ge_one (hb : 4 ≤ b) {u : Fin n → ℝ} (hu : ∑ i, u i^2 = 1) :
    1 ≤ weight b u := by
  rw [weight_identity hb hu,le_add_iff_nonneg_right]
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem mean_branch (w : Catalyst n) (p : Spectrum m) (f : ℝ → ℝ) :
    mean (branch w p) f = ∑ i, ∑ j, w i^2*p j*f (info (w i)+ -log (p j)) := by
  unfold mean
  rw [sum_branch w p (fun y => y^2 * f (info y))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [info,mul_pow,sq_sqrt (p.nonneg j)]
  by_cases hw : w i = 0
  · simp [hw]
  by_cases hp : p j = 0
  · simp [hp]
  rw [log_mul (pow_ne_zero _ hw) hp,neg_add]

theorem mean_diff (w : Catalyst n) (p : Spectrum m) (f : ℝ → ℝ) :
    mean (branch w p) f - mean w f =
    ∑ i, ∑ j, w i^2 * p j * (f (info (w i)+ -log (p j)) - f (info (w i))) := by
  rw [mean_branch]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,p.unit,mul_one,mean]

theorem product_drift (w : Catalyst n) (p : Spectrum m) (b : ℝ) :
    b^2 * (mean (branch w p) (test b)-mean w (test b)) - coefficient b*entropy p*weight b w =
    ∑ i, ∑ j, w i^2 * p j *
      (b^2 * (test b (info (w i)+ -log (p j))-test b (info (w i))) -
        coefficient b*(-log (p j))*secant b (info (w i))^2) := by
  rw [mean_diff]
  unfold weight mean
  simp only [entropy,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end Borrowing
