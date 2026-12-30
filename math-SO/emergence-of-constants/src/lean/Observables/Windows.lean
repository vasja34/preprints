import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Observables
open Filter Topology Real

theorem rescaled_limits (X δ : ℕ → ℝ) (c : ℝ) (small : Tendsto δ atTop (𝓝 0))
    (lo : ∀ᶠ i in atTop, c*(1-δ i)^2 ≤ X i)
    (hi : ∀ᶠ i in atTop, X i ≤ c*(1+δ i)^2) :
    Tendsto X atTop (𝓝 c) := by
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have l := ((one.sub small).pow 2).const_mul c
  have u := ((one.add small).pow 2).const_mul c
  simp only [sub_zero, add_zero, one_pow, mul_one] at l u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u lo hi

theorem area_limit (A W r h δ : ℕ → ℝ) (hp : ∀ i, 0 < h i) (rp : ∀ i, 0 < r i)
    (small : Tendsto δ atTop (𝓝 0))
    (disk : ∀ᶠ i in atTop, π*(1-δ i)^2 ≤ h i*A i/r i^2 ∧ h i*A i/r i^2 ≤ π*(1+δ i)^2)
    (box : ∀ᶠ i in atTop, 4*(1-δ i)^2 ≤ h i*W i/r i^2 ∧ h i*W i/r i^2 ≤ 4*(1+δ i)^2) :
    Tendsto (fun i => 4*A i/W i) atTop (𝓝 π) := by
  have d := rescaled_limits (fun i => h i*A i/r i^2) δ π small
    (disk.mono fun _ hi => hi.1) (disk.mono fun _ hi => hi.2)
  have b := rescaled_limits (fun i => h i*W i/r i^2) δ 4 small
    (box.mono fun _ hi => hi.1) (box.mono fun _ hi => hi.2)
  have f := (d.const_mul 4).div b (by norm_num)
  rw [show 4*π/4=π by ring] at f
  refine f.congr' (Eventually.of_forall ?_)
  intro i
  have hr := rp i
  have hh := hp i
  change 4*(h i*A i/r i^2)/(h i*W i/r i^2) = _
  rw [← mul_div_assoc,div_div_div_cancel_right₀ (by positivity)]
  rw [← mul_assoc, mul_comm (4:ℝ), mul_assoc, mul_div_mul_left _ _ hh.ne']

theorem corner_limit (D r a : ℕ → ℝ) (rp : ∀ i, 0 < r i)
    (gap : Tendsto (fun i => a i/r i) atTop (𝓝 0))
    (size : Tendsto r atTop atTop)
    (bound : ∀ᶠ i in atTop, √2*(r i-a i)-a i-1 ≤ D i ∧ D i ≤ √2*r i) :
    Tendsto (fun i => D i/r i) atTop (𝓝 (√2)) := by
  have o : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have lo := (((o.sub gap).const_mul (√2)).sub gap).sub (o.div_atTop size)
  simp only [sub_zero,mul_one] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [bound] with i hi
    have hh := rp i
    change √2*(1-a i/r i)-a i/r i-1/r i ≤ D i/r i
    field_simp
    linarith [hi.1]
  · filter_upwards [bound] with i hi using (div_le_iff₀ (rp i)).mpr hi.2

theorem chord_deficit (m : ℕ) (hm : 0 < m) (p : ℝ)
    (ht : p / m < π/2) : 4*p/(2*m+1:ℝ) < π := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [div_lt_iff₀ h] at ht
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [Real.pi_pos]

end Observables
