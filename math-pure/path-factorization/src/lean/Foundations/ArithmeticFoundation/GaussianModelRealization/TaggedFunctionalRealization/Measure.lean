-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework

theorem t_le_real (μ : Measure ℝ) [IsFiniteMeasure μ] {t c : ℝ}
    (h : ∀ c' < c, t ≤ μ.real (Ici c')) : t ≤ μ.real (Ici c) := by
  obtain ⟨u, mono, lt, lim⟩ := exists_seq_strictMono_tendsto c
  have inter : ⋂ n, Ici (u n) = Ici c := by
    ext x
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun hx => le_of_tendsto' lim hx, fun hx n => (lt n).le.trans hx⟩
  have conv := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => Ici (u n))
    (fun _ => measurableSet_Ici.nullMeasurableSet) (fun _ _ hmn => Ici_subset_Ici.2 (mono.monotone hmn))
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at conv
  exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp conv) fun n => h _ (lt n)

theorem measure_ext_of_ici_eq_measure {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c c', c < c' → μ.real (Ici c') ≤ ν.real (Ici c))
    (h' : ∀ c c', c < c' → ν.real (Ici c') ≤ μ.real (Ici c)) : μ = ν :=
  Measure.ext_of_Ici _ _ fun c => (measureReal_eq_measureReal_iff).1 <| le_antisymm
    (t_le_real ν fun c' hc => h c' c hc) (t_le_real μ fun c' hc => h' c' c hc)

theorem all_integrable_exp_set_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ'] {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (int : ∀ t, Integrable (fun ω => Real.exp (t * X ω)) μ) (h : mgf X μ = mgf Y μ') : μ.map X = μ'.map Y := by
  have all : integrableExpSet X μ = univ := eq_univ_of_forall int
  refine Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable (funext fun z => ?_)
  exact eqOn_complexMGF_of_mgf h (by simp [all])

def expMeasure (ν : Measure (ℝ × ℝ)) (s t : ℝ) : ℝ := ∫ p, Real.exp (s * p.1 + t * p.2) ∂ν

def IntegrableExpCondition (ν : Measure (ℝ × ℝ)) : Prop := ∀ s t : ℝ, Integrable (fun p : ℝ × ℝ => Real.exp (s * p.1 + t * p.2)) ν

theorem mono_fun_prop {ν : Measure (ℝ × ℝ)} (h₁ : ∀ s, Integrable (fun p : ℝ × ℝ => Real.exp (s * p.1)) ν)
    (h₂ : ∀ t, Integrable (fun p : ℝ × ℝ => Real.exp (t * p.2)) ν) : IntegrableExpCondition ν := fun s t => by
  refine ((h₁ (2 * s)).add (h₂ (2 * t))).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases le_total (s * p.1) (t * p.2) with hp | hp
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le

theorem IntegrableExpCondition.analytic_on_nhd_gt_exp {ν : Measure (ℝ × ℝ)} (h : IntegrableExpCondition ν) (u v : ℝ) :
    AnalyticOnNhd ℝ (fun τ => expMeasure ν (1 + τ * u) (1 + τ * v)) univ := by
  have sum : ∀ (τ : ℝ) (p : ℝ × ℝ), (1 * p.1 + 1 * p.2) + τ * (u * p.1 + v * p.2) =
      (1 + τ * u) * p.1 + (1 + τ * v) * p.2 := fun τ p => by ring
  set f : ℝ × ℝ → ℝ := fun p => 1 * p.1 + 1 * p.2 with hf
  have all : integrableExpSet (fun p : ℝ × ℝ => u * p.1 + v * p.2) (ν.tilted f) = univ :=
    eq_univ_of_forall fun τ => (integrable_tilted_iff (h 1 1) _).2 <| by
      simpa only [smul_eq_mul, ← Real.exp_add, sum] using h (1 + τ * u) (1 + τ * v)
  have analyticAtGtPolynomial := analyticOnNhd_mgf (X := fun p : ℝ × ℝ => u * p.1 + v * p.2) (μ := ν.tilted f)
  rw [all, interior_univ] at analyticAtGtPolynomial
  rcases eq_zero_or_neZero ν with rfl | _
  · simpa [expMeasure] using analyticOnNhd_const
  have pos : 0 < ∫ p, Real.exp (f p) ∂ν := integral_exp_pos (h 1 1)
  convert analyticAtGtPolynomial.mul (analyticOnNhd_const (v := ∫ p, Real.exp (f p) ∂ν)) using 2 with τ
  rw [mgf, integral_exp_tilted, div_mul_cancel₀ _ pos.ne']
  simp only [expMeasure, Pi.add_apply, hf, sum]

theorem exp_identity_measure {ν γ : Measure (ℝ × ℝ)} (hν : IntegrableExpCondition ν) (hγ : IntegrableExpCondition γ)
    (h : ∀ s > 0, ∀ t > 0, expMeasure ν s t = expMeasure γ s t) (s t : ℝ) : expMeasure ν s t = expMeasure γ s t := by
  have is_open_mem_target : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
    (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually (lt_mem_nhds (by simp))
  have eq := (hν.analytic_on_nhd_gt_exp (s - 1) (t - 1)).eq_of_eventuallyEq (hγ.analytic_on_nhd_gt_exp (s - 1) (t - 1)) (z₀ := 0)
    (((is_open_mem_target (s - 1)).and (is_open_mem_target (t - 1))).mono fun τ hτ => h _ hτ.1 _ hτ.2)
  simpa using congrFun eq 1

theorem measure_ext_of_char_fun_dual_eq {ν γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] [IsFiniteMeasure γ] (hν : IntegrableExpCondition ν)
    (hγ : IntegrableExpCondition γ) (h : ∀ s > 0, ∀ t > 0, expMeasure ν s t = expMeasure γ s t) : ν = γ := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨a, b, form⟩ : ∃ a b : ℝ, ∀ (τ : ℝ) (p : ℝ × ℝ), τ * L p = τ * a * p.1 + τ * b * p.2 := by
    refine ⟨L (1, 0), L (0, 1), fun τ p => ?_⟩
    have : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]; ring
  have law : ν.map L = γ.map L := all_integrable_exp_set_eq L.measurable L.measurable
    (fun τ => by simpa only [form] using hν _ _)
    (funext fun τ => by simpa only [mgf, expMeasure, form] using exp_identity_measure hν hγ h _ _)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, law]

def measureTaggedFunctionalRealization (p q s : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z => (p * z.1, q * z.1 + s * z.2)

instance (p q s : ℝ) : IsProbabilityMeasure (measureTaggedFunctionalRealization p q s) := by
  unfold measureTaggedFunctionalRealization; infer_instance

theorem exp_identity_pair (t : ℝ) : ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t

private theorem elim_identity_hcoord_each (p q s a b : ℝ) (z : ℝ × ℝ) : Real.exp (a * (p * z.1) + b * (q * z.1 + s * z.2)) =
    Real.exp ((a * p + b * q) * z.1) * Real.exp (b * s * z.2) := by
  rw [← Real.exp_add]; congr 1; ring

theorem measure_in_proof_measure (p q s : ℝ) : IntegrableExpCondition (measureTaggedFunctionalRealization p q s) := fun a b => by
  rw [measureTaggedFunctionalRealization, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, elim_identity_hcoord_each] using
    (integrable_exp_mul_gaussianReal (a * p + b * q)).mul_prod (integrable_exp_mul_gaussianReal (b * s))

theorem exp_identity_tagged_functional_realization (p q s a b : ℝ) :
    expMeasure (measureTaggedFunctionalRealization p q s) a b = Real.exp (((a * p + b * q) ^ 2 + (b * s) ^ 2) / 2) := by
  rw [expMeasure, measureTaggedFunctionalRealization, integral_map (by fun_prop) (by fun_prop)]
  simp only [elim_identity_hcoord_each]
  rw [integral_prod_mul (fun x => Real.exp ((a * p + b * q) * x)) fun x => Real.exp (b * s * x),
    exp_identity_pair, exp_identity_pair, ← Real.exp_add, add_div]

end ArithmeticProofFramework
