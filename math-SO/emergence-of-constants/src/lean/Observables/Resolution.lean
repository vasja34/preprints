import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Observables

open Filter Topology Real

theorem strict_gap (v theta : ℝ) (hv : 0 < v) (ht : 1 < theta) :
    exp 1 < exp v / v * theta := by
  have h : v ≤ exp (v-1) := by linarith [add_one_le_exp (v-1)]
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h
  have k : exp 1 ≤ exp v / v := (le_div_iff₀ hv).mpr (by linarith)
  exact lt_of_le_of_lt k (lt_mul_of_one_lt_right (by positivity) ht)

theorem resolved_squeeze (f a b E : ℕ → ℝ)
    (hf : Tendsto f atTop (𝓝 (exp 1))) (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0))
    (lower : ∀ᶠ i in atTop, f i * ((1-a i)/(1+b i))^2 ≤ E i)
    (upper : ∀ᶠ i in atTop, E i ≤ f i * ((1+a i)/(1-b i))^2) :
    Tendsto E atTop (𝓝 (exp 1)) := by
  have o : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have l := hf.mul (((o.sub ha).div (o.add hb) (by norm_num)).pow 2)
  have u := hf.mul (((o.add ha).div (o.sub hb) (by norm_num)).pow 2)
  simp only [sub_zero, add_zero, div_one, one_pow, mul_one] at l u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u lower upper

theorem budget_interval (F eta eps E : ℝ) (he : 0 ≤ eps) (hh : 0 ≤ eta) (hs : eps < 1)
    (ht : eta < 1) (hf : F ≤ exp 1) (c : ℝ) (hc : 0 ≤ c) (hk : exp 1 ≤ F*c)
    (l : F*((1-eps)/(1+eta))^2 ≤ E) (u : E ≤ F*((1+eps)/(1-eta))^2) :
    E / ((1+eps)/(1-eta))^2 ≤ exp 1 ∧ exp 1 ≤ E*c / ((1-eps)/(1+eta))^2 := by
  have hp : 0 < 1-eta := by linarith
  have hq : 0 < 1-eps := by linarith
  constructor
  · exact (div_le_iff₀ (by positivity)).mpr (u.trans
      (mul_le_mul_of_nonneg_right hf (by positivity)))
  · apply (le_div_iff₀ (by positivity)).mpr
    exact le_trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right l hc)

theorem coarse_divergence (q z : ℕ → ℝ) (hs : Tendsto q atTop atTop)
    (hz : Tendsto z atTop atTop) :
    Tendsto (fun i => q i / (3*(1+2*q i/z i))) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  let c := max m 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hs.eventually (eventually_ge_atTop (6*c)),
    hz.eventually (eventually_ge_atTop (12*c))] with i a b
  have sp : 0 < q i := by linarith
  have zp : 0 < z i := by linarith
  apply le_trans (le_max_left m 1)
  apply (le_div_iff₀ (by positivity)).mpr
  change c * _ ≤ _
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr b) sp.le, mul_nonneg (sub_nonneg.mpr a) zp.le]

end Observables
