module

public import HiddenDimension.Score
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace FlagRanks
open MeasureTheory

/-- The field and carrier are part of each observation. No common dimension is imposed. -/
structure Draw where
  K : Type
  V : Type
  [field : Field K]
  [group : AddCommGroup V]
  [space : Module K V]
  [finite : FiniteDimensional K V]
  pos : 0 < Module.finrank K V
  A : ℕ → Submodule K V
  B : ℕ → Submodule K V
  C : ℕ → Submodule K V

attribute [local instance] Draw.field Draw.group Draw.space Draw.finite

noncomputable def Draw.dim (w : Draw) := Module.finrank w.K w.V

noncomputable def Draw.stat (w : Draw) (j : ℕ) := (score w.A w.B w.C j : ℝ) / w.dim

def event {Ω : Type*} (run : Ω → Draw) (j : ℕ) := {ω | 2^(j+1) ≤ (run ω).dim}

theorem probability_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (run : Ω → Draw) (j : ℕ)
    (hs : MeasurableSet (event run j)) (hg : Integrable (fun ω => (run ω).stat j) μ) :
    (2:ℝ)^(j+1) * max (∫ ω, (run ω).stat j ∂μ) 0 ≤ μ.real (event run j) := by
  rw [mul_max_of_nonneg _ _ (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (j+1)), mul_zero]
  refine max_le ?_ ENNReal.toReal_nonneg
  rw [← integral_const_mul, ← integral_indicator_one hs]
  apply integral_mono (hg.const_mul _) ((integrable_const (1:ℝ)).indicator hs)
  intro ω
  have h := normalized (run ω).A (run ω).B (run ω).C j (run ω).pos
  change (2:ℝ)^(j+1) * (run ω).stat j ≤ if 2^(j+1) ≤ (run ω).dim then 1 else 0 at h
  by_cases p : ω ∈ event run j
  · rw [Set.indicator_of_mem p]
    rwa [ite_eq_left (show 2^(j+1) ≤ (run ω).dim from p)] at h
  · rw [Set.indicator_of_notMem p]
    rwa [ite_eq_right (show ¬ 2^(j+1) ≤ (run ω).dim from p)] at h

end FlagRanks
