module

public import History.Normal
public import History.Observation

@[expose] public section

/-! From the nested pair computation to a limit for each of the same
two channels. The endpoint information has no asymptotic role by itself. -/
namespace History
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

theorem power_rate (n : Normal Q φ) (k : ℕ) :
    Tendsto (cost (fun u => Q u ^ k)) atTop (𝓝 (k:ℝ)) := by
  have t := (normal_rate n).const_mul (k:ℝ)
  rw [mul_one] at t
  refine t.congr (fun u => ?_)
  unfold cost
  rw [log_pow]
  ring

theorem rate_two (n : Normal Q φ) (M : ℝ → ℝ) (c : ℝ) (hc : 3 * Q c < 1)
    (bd : ∀ u : ℝ, 0 ≤ u → (1-3*Q c) * Q (√2*u+c) ≤ M u ∧ M u ≤ Q u^2) :
    Tendsto (cost M) atTop (𝓝 2) := by
  have aux : ∀ᶠ u : ℝ in atTop, (1-3*Q c)*φ 0 * exp (-((√2*u+(c+1))^2)/2) ≤ M u ∧
      M u ≤ φ 0 ^ 2 * exp (-((√2*u+0)^2)/2) := by
    filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (-c)] with u hu hv
    have h : 0 ≤ √2*u+c := by
      have sq : 1 ≤ √(2:ℝ) := by norm_num
      nlinarith
    obtain ⟨lb,ub⟩ := bd u (zero_le_one.trans hu)
    constructor
    · rw [mul_assoc, ← add_assoc]
      exact (mul_le_mul_of_nonneg_left (normal_floor n h) (by linarith)).trans lb
    · have t := pow_le_pow_left₀ (n.pos u).le (normal_ceiling n hu) 2
      rw [mul_pow, sq (exp _), ← Real.exp_add] at t
      rw [add_zero, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      convert ub.trans t using 3
      ring
  have r := squeeze_rate (mul_pos (sub_pos.mpr hc) n.atZero) (pow_pos n.atZero 2) aux
  rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at r

end
end History
