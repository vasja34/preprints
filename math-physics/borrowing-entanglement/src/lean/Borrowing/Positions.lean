module

public import Borrowing.Adjustment

@[expose] public section

/-! The position has two-sided secant bounds, including across corners. -/
noncomputable section
namespace Borrowing
open Real Filter MeasureTheory Set
variable {m : ℕ} {p : Spectrum m} (U : Adjustment p) (j : Fin m)

theorem position_secant {a b : ℝ} (hab : a ≤ b) :
    p j/2*(exp b-exp a) ≤ logPosition U j b - logPosition U j a ∧
      logPosition U j b - logPosition U j a ≤ 3/2*p j*(exp b-exp a) := by
  have hc := log_position_continuous U j
  have hlo : Monotone (fun t => logPosition U j t-p j/2*exp t) := by
    apply cofinite_increase (hc.sub (continuous_const.mul continuous_exp))
    filter_upwards [U.regular] with t ht
    refine ⟨_,(log_position_slope U j ht).sub ((hasDerivAt_exp t).const_mul _),?_⟩
    rw [sub_nonneg,mul_comm (p j/2)]
    exact mul_le_mul_of_nonneg_left (share_limits U j t).1 (exp_pos _).le
  have hhi : Monotone (fun t => 3/2*p j*exp t-logPosition U j t) := by
    apply cofinite_increase ((continuous_const.mul continuous_exp).sub hc)
    filter_upwards [U.regular] with t ht
    refine ⟨_,((hasDerivAt_exp t).const_mul _).sub (log_position_slope U j ht),?_⟩
    rw [sub_nonneg,mul_comm (3/2*p j)]
    exact mul_le_mul_of_nonneg_left (share_limits U j t).2 (exp_pos _).le
  constructor <;> linarith only [hlo hab,hhi hab]

theorem position_strict (hp : 0 < p j) : StrictMono (logPosition U j) := by
  intro x y h
  exact sub_pos.mp ((mul_pos (half_pos hp)
    (sub_pos.mpr (exp_strictMono h))).trans_le (position_secant U j h.le).1)

theorem position_bounds (t : ℝ) :
    p j*exp t/2 ≤ logPosition U j t ∧ logPosition U j t ≤ 2*p j*exp t := by
  have he := mul_nonneg (p.nonneg j) (exp_pos t).le
  have h := abs_le.mp (U.small j t)
  unfold logPosition
  constructor <;> nlinarith only [he,h.1,h.2,
    mul_le_mul_of_nonneg_left h.1 he,mul_le_mul_of_nonneg_left h.2 he]

theorem position_range (hp : 0 < p j) : range (logPosition U j) = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact lt_of_lt_of_le (by positivity : 0 < p j*exp t/2) (position_bounds U j t).1
  intro hx
  change 0 < x at hx
  let a := log (x/(2*p j))
  let b := log (2*x/p j)
  have hab : a ≤ b := log_le_log (by positivity) (by field_simp; linarith)
  have hl : logPosition U j a ≤ x := by
    apply (position_bounds U j a).2.trans
    rw [show exp a = x/(2*p j) from exp_log (by positivity)]
    exact le_of_eq (by field_simp)
  have hu : x ≤ logPosition U j b := by
    apply le_trans _ (position_bounds U j b).1
    rw [show exp b = 2*x/p j from exp_log (by positivity)]
    exact le_of_eq (by field_simp)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hab (log_position_continuous U j).continuousOn
    (show x ∈ Icc _ _ from ⟨hl,hu⟩)
  exact ⟨z,hz⟩

theorem log_marginal (hp : 0 < p j) (f : ℝ → ℝ) (hf : Integrable f ray) :
    Integrable (fun t => exp t * localShare U j t * f (logPosition U j t)) ∧
    (∫ t, exp t * localShare U j t * f (logPosition U j t)) = ∫ y, f y ∂ray := by
  apply cofinite_substitution (position_strict U j hp) (position_range U j hp) _ _ hf
  filter_upwards [U.regular] with t ht
  exact ⟨log_position_slope U j ht,mul_nonneg (exp_pos _).le
    ((half_pos hp).le.trans (share_limits U j t).1)⟩

end Borrowing
