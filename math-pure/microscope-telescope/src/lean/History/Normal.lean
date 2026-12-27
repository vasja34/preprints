module

public import History.Geometry
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Analytic inputs are ordinary one-dimensional laws. No joint law of
three Gaussian variables is postulated. -/
namespace History
noncomputable section
open Real MeasureTheory Filter Set Topology
variable {Q φ : ℝ → ℝ}

structure Normal (Q φ : ℝ → ℝ) : Prop where
  density : ∀ x, φ x = φ 0 * exp (-(x^2)/2)
  atZero : 0 < φ 0
  tail : ∀ x, (∫ z in Ioi x, φ z) = Q x
  integrable : Integrable φ
  pos : ∀ x, 0 < Q x
  anti : Antitone Q
  vanish : Tendsto Q atTop (𝓝 0)
  deriv : ∀ x, HasDerivAt Q (-φ x) x

theorem density_pos (n : Normal Q φ) (x : ℝ) : 0 < φ x := by
  rw [n.density x]
  exact mul_pos n.atZero (exp_pos _)

theorem loss_integral (n : Normal Q φ) (s : ℝ) :
    (∫ z in Ioi s, φ z * Q z) = Q s ^ 2 / 2 := by
  have hd (x : ℝ) (_ : x ∈ Ici s) :
      HasDerivAt (fun y => -(Q y ^ 2) / 2) (φ x * Q x) x := by
    convert (((n.deriv x).pow 2).neg.div_const 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have h0 : Tendsto (fun y => -(Q y ^ 2) / 2) atTop (𝓝 0) := by
    simpa using ((n.vanish.pow 2).neg.div_const 2)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun x _ => (mul_pos (density_pos n x) (n.pos x)).le) h0]
  ring

theorem shifted_loss (n : Normal Q φ) (v c : ℝ) :
    (∫ z in Ioi (v+c), φ z * Q (z-v)) ≤ Q c * Q (v+c) := by
  have cmp (z : ℝ) (hz : z ∈ Ioi (v+c)) : φ z * Q (z-v) ≤ Q c * φ z := by
    rw [mul_comm (Q c)]
    exact mul_le_mul_of_nonneg_left (n.anti (by linarith [mem_Ioi.mp hz])) (density_pos n z).le
  have hi : IntegrableOn (fun z => Q c * φ z) (Ioi (v+c)) :=
    (n.integrable.const_mul _).integrableOn
  have hj : IntegrableOn (fun z => φ z * Q (z-v)) (Ioi (v+c)) := by
    have hc : Continuous Q := continuous_iff_continuousAt.mpr fun x => (n.deriv x).continuousAt
    refine hi.mono' (n.integrable.aestronglyMeasurable.restrict.mul
      ((hc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := v+c))] with z hz
    rw [Real.norm_of_nonneg (mul_pos (density_pos n z) (n.pos _)).le]
    exact cmp z hz
  have h := setIntegral_mono_on hj hi measurableSet_Ioi cmp
  rw [integral_const_mul, n.tail] at h
  exact h

theorem normal_floor (n : Normal Q φ) {x : ℝ} (hx : 0 ≤ x) :
    φ 0 * exp (-((x+1)^2)/2) ≤ Q x := by
  have sub : Ioc x (x+1) ⊆ Ioi x := fun _ hz => hz.1
  have le (z : ℝ) (hz : z ∈ Ioc x (x+1)) : φ (x+1) ≤ φ z := by
    rw [n.density (x+1), n.density z]
    apply mul_le_mul_of_nonneg_left _ n.atZero.le
    apply exp_monotone
    nlinarith [hz.1, hz.2]
  have h := setIntegral_mono_on (integrableOn_const (C := φ (x+1)) (measure_Ioc_lt_top.ne))
    n.integrable.integrableOn measurableSet_Ioc le
  rw [setIntegral_const, volume_real_Ioc, show x+1-x=1 by ring, max_eq_left zero_le_one,
    one_smul, n.density (x+1)] at h
  rw [← n.tail x]
  exact h.trans (setIntegral_mono_set n.integrable.integrableOn
    (Eventually.of_forall fun z => (density_pos n z).le) (Eventually.of_forall sub))

theorem normal_ceiling (n : Normal Q φ) {x : ℝ} (hx : 1 ≤ x) :
    Q x ≤ φ 0 * exp (-(x^2)/2) := by
  let f := fun y : ℝ => -(φ 0 * exp (-(y^2)/2))
  have hd (z : ℝ) (_ : z ∈ Ici x) : HasDerivAt f (z * φ z) z := by
    unfold f
    rw [n.density z]
    convert (((((hasDerivAt_id' z).pow 2).neg.div_const 2).exp).const_mul (φ 0)).neg using 1
    simp
    ring
  have hm : Tendsto (fun y : ℝ => -(y^2)/2) atTop atBot := by
    have hpow : Tendsto (fun y : ℝ => y^2/2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
    simpa only [neg_div, Function.comp_def] using tendsto_neg_atTop_atBot.comp hpow
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa [f, Function.comp_def] using ((tendsto_exp_atBot.comp hm).const_mul (φ 0)).neg
  have le (z : ℝ) (hz : z ∈ Ioi x) : φ z ≤ z * φ z :=
    le_mul_of_one_le_left (density_pos n z).le (hx.trans (mem_Ioi.mp hz).le)
  have nn (z : ℝ) (hz : z ∈ Ioi x) : 0 ≤ z * φ z := (density_pos n z).le.trans (le z hz)
  have h := setIntegral_mono_on n.integrable.integrableOn
    (integrableOn_Ioi_deriv_of_nonneg' hd nn hf) measurableSet_Ioi le
  rw [n.tail x, integral_Ioi_of_hasDerivAt_of_nonneg' hd nn hf] at h
  simpa [f] using h

end
end History
