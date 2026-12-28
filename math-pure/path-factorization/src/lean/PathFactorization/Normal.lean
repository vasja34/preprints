module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Explicit bounds for a standard Gaussian and its possibly singular regressions. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ProbabilityTheory MeasureTheory Set ArithmeticProofFramework

abbrev normal := gaussianReal 0 1

def Q (x : ℝ) : ℝ := normal.real (Ici x)

theorem normal_upper {x : ℝ} (hx : 0 ≤ x) : Q x ≤ Real.exp (-x ^ 2 / 2) := by
  have ht := measure_ge_le_exp_mul_mgf (X := id) (μ := normal) x hx
    (integrable_exp_mul_gaussianReal x)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at ht
  refine ht.trans (Real.exp_le_exp.mpr ?_)
  simp only [NNReal.coe_one]
  linarith

theorem normal_lower {x : ℝ} (hx : 0 ≤ x) : Real.exp (-(x+1)^2 / 2) / 3 ≤ Q x := by
  let k := Real.exp (-(x+1)^2 / 2) / 3
  have hi : (∫ _ in Icc x (x+1), k) ≤ ∫ y in Icc x (x+1), gaussianPDFReal 0 1 y := by
    refine setIntegral_mono_on (integrableOn_const ?_) (integrable_gaussianPDFReal 0 1).restrict
      measurableSet_Icc ?_
    · finiteness
    intro y hy
    have h₁ : (1:ℝ) / 3 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        ((Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩)
    have h₂ : Real.exp (-(x+1)^2 / 2) ≤ Real.exp (-y^2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hy.1, hy.2])
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    unfold k
    linarith [mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)]
  rw [setIntegral_const, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left zero_le_one,
    one_smul] at hi
  apply le_trans _ (measureReal_mono (μ := normal) (show Icc x (x+1) ⊆ Ici x from fun _ h => h.1))
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal ((show 0 ≤ k by unfold k; positivity).trans hi)]
  exact hi

theorem opposite_tail (h : ℝ) : normal.real (Iic (-h)) = Q h := by
  have he : Iic (-h) = (fun z : ℝ => -z) ⁻¹' Ici h := by
    ext
    simp
  rw [he, measureReal_def, ← Measure.map_apply (show Measurable (fun z : ℝ => -z) by fun_prop) measurableSet_Ici,
    gaussianReal_map_neg, neg_zero]
  rfl

abbrev joint (β σ x y : ℝ) := bivariateGaussianTail 1 β σ x y

theorem regression_loss {x b β σ u h : ℝ}
    (good : ∀ s w : ℝ, x ≤ s → s < u → -h < w → b ≤ β * s + σ * w) :
    Q x - joint β σ x b ≤ Q u + Q x * Q h := by
  let S := {z : ℝ × ℝ | x ≤ 1 * z.1 ∧ b ≤ β * z.1 + σ * z.2}
  have hs : MeasurableSet S :=
    (measurableSet_le (measurable_const (a:=x))
      (show Measurable (fun z : ℝ × ℝ => 1 * z.1) by fun_prop)).inter
      (measurableSet_le (measurable_const (a:=b))
        (show Measurable (fun z : ℝ × ℝ => β * z.1 + σ * z.2) by fun_prop))
  have ht : (Ici x ×ˢ (univ : Set ℝ)) \ S ⊆
      (Ici u ×ˢ univ) ∪ (Ici x ×ˢ Iic (-h)) := by
    intro z hz
    rcases le_or_gt u z.1 with hu|hu
    · exact Or.inl ⟨hu, trivial⟩
    rcases le_or_gt z.2 (-h) with hw|hw
    · exact Or.inr ⟨hz.1.1,hw⟩
    exact False.elim (hz.2 ⟨by rw [one_mul]; exact hz.1.1,good _ _ hz.1.1 hu hw⟩)
  have hl := (measureReal_mono (μ := normal.prod normal) ht).trans (measureReal_union_le _ _)
  have hsub : S ⊆ Ici x ×ˢ univ := fun _ hz => ⟨by simpa using hz.1,trivial⟩
  rw [measureReal_sdiff hsub hs, measureReal_prod_prod,measureReal_prod_prod,
    measureReal_prod_prod, opposite_tail] at hl
  simpa [S, Q, joint, bivariateGaussianTail] using hl

theorem regression_upper {x b β σ u h : ℝ}
    (good : ∀ s w : ℝ, x ≤ s → s < u → w < h → β * s + σ * w < b) :
    joint β σ x b ≤ Q u + Q x * Q h := by
  have ht : {z : ℝ × ℝ | x ≤ 1 * z.1 ∧ b ≤ β * z.1 + σ * z.2} ⊆
      (Ici u ×ˢ univ) ∪ (Ici x ×ˢ Ici h) := by
    intro z hz
    have hx : x ≤ z.1 := by simpa using hz.1
    rcases le_or_gt u z.1 with hu|hu
    · exact Or.inl ⟨hu,trivial⟩
    exact Or.inr ⟨hx,le_of_not_gt fun hw => (good _ _ hx hu hw).not_ge hz.2⟩
  have hl := (measureReal_mono (μ := normal.prod normal) ht).trans (measureReal_union_le _ _)
  rw [measureReal_prod_prod, measureReal_prod_prod] at hl
  simpa [Q, joint, bivariateGaussianTail] using hl

end PathFactorization
