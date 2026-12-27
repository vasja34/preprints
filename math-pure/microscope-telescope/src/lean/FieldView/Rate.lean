module

public import FieldView.Normal

@[expose] public section

/-! One-dimensional logarithmic bounds. The first three results are
adapted from One Revealing Measurement among 408, History.Rate. -/
namespace FieldView
noncomputable section
open Real MeasureTheory Filter Set Topology

def cost (M : ℝ → ℝ) (x : ℝ) := -2 * log (M x) / x^2

theorem exp_rate (a b K : ℝ) (hK : 0 < K) :
    Tendsto (cost (fun u => K * exp (-((a*u+b)^2)/2))) atTop (𝓝 (a^2)) := by
  have l : Tendsto (fun u : ℝ => b / u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have m : Tendsto (fun u : ℝ => (2 * log K)/u^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have t : Tendsto (fun u : ℝ => (a + b/u)^2 - 2*log K/u^2) atTop (𝓝 (a^2)) := by
    simpa using ((tendsto_const_nhds (x := a) |>.add l).pow 2).sub m
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  unfold cost
  rw [log_mul hK.ne' (exp_pos _).ne', log_exp]
  field_simp
  ring

theorem squeeze_rate {M : ℝ → ℝ} {a b c K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (bounds : ∀ᶠ u in atTop, K * exp (-((a*u+b)^2)/2) ≤ M u ∧
      M u ≤ L * exp (-((a*u+c)^2)/2)) :
    Tendsto (cost M) atTop (𝓝 (a^2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (exp_rate a c L hL)
    (exp_rate a b K hK) ?_ ?_
  · filter_upwards [bounds] with u hu
    apply div_le_div_of_nonneg_right _ (sq_nonneg u)
    exact mul_le_mul_of_nonpos_left
      (log_le_log ((mul_pos hK (exp_pos _)).trans_le hu.1) hu.2) (by norm_num)
  · filter_upwards [bounds] with u hu
    apply div_le_div_of_nonneg_right _ (sq_nonneg u)
    exact mul_le_mul_of_nonpos_left (log_le_log (mul_pos hK (exp_pos _)) hu.1) (by norm_num)

variable {Q φ : ℝ → ℝ}
theorem normal_rate (n : Normal Q φ) : Tendsto (cost Q) atTop (𝓝 1) := by
  have bd : ∀ᶠ u in atTop, φ 0 * exp (-(((1:ℝ)*u+1)^2)/2) ≤ Q u ∧
      Q u ≤ φ 0 * exp (-(((1:ℝ)*u+0)^2)/2) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    simpa using And.intro (normal_floor n (zero_le_one.trans hu)) (normal_ceiling n hu)
  simpa using squeeze_rate n.atZero n.atZero bd

theorem chart_rate (n : Normal Q φ) (M : ℝ → ℝ) {a L : ℝ}
    (ha : 0 < a) (bound : ∀ t : ℝ, 0 ≤ t → Q (a*t+L)/2 ≤ M t ∧ M t ≤ Q (a*t)) :
    Tendsto (cost M) atTop (𝓝 (a^2)) := by
  have lead : Tendsto (fun x : ℝ => a*x) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  apply squeeze_rate (b := L+1) (c := 0) (half_pos n.atZero) n.atZero
  filter_upwards [eventually_ge_atTop (0:ℝ), lead.eventually (eventually_ge_atTop (1:ℝ)),
    lead.eventually (eventually_ge_atTop (-L))] with t ht ht1 ht2
  obtain ⟨lo,hi⟩ := bound t ht
  change -L ≤ a*t at ht2
  rw [← add_assoc, add_zero, div_mul_eq_mul_div]
  exact ⟨(div_le_div_of_nonneg_right (normal_floor n (by linarith : 0 ≤ a*t+L))
    (by norm_num : (0:ℝ) ≤ 2)).trans lo, hi.trans (normal_ceiling n ht1)⟩


/-- An upper estimate at the same linear scale as the successful witness
identifies the rate, thereby ruling out a stronger common witness. -/
theorem witness_limit (n : Normal Q φ) (M : ℝ → ℝ) {a L R : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) (l : ∀ t : ℝ, 0 ≤ t → Q (a*t+L)/2 ≤ M t)
    (rate : Tendsto (cost M) atTop (𝓝 R)) : R ≤ a^2 := by
  have lower : Tendsto (cost (fun t => Q (a*t+L)/2)) atTop (𝓝 (a^2)) := by
    apply chart_rate n _ (L := L) ha
    intro t _
    exact ⟨le_rfl,(half_le_self (n.pos _).le).trans (n.anti (by linarith))⟩
  apply le_of_tendsto_of_tendsto rate lower
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  unfold cost
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
    (log_le_log (half_pos (n.pos _)) (l t ht)) (by norm_num)) (sq_nonneg t)

end
end FieldView
