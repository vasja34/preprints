module

public import FlagResolution.Reports

/-! # Probability laws on countably many flag triples -/

@[expose] public section
noncomputable section
namespace FlagResolution
open MeasureTheory

variable {ι : Type} [MeasurableSpace ι] {μ : Measure ι}

theorem unit_int [IsFiniteMeasure μ] {f : ι → ℝ} (m : AEMeasurable f μ)
    (h : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) : Integrable f μ :=
  Integrable.mono' (integrable_const (1:ℝ)) m.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (h t).1]; exact (h t).2

namespace Mix

variable [Countable ι] [sm : MeasurableSingletonClass ι]

structure Mass (ι : Type) where
  value : ι → ℝ
  pos : ∀ i, 0 ≤ value i
  total : HasSum value 1

variable (p : Mass ι)

def measure : Measure ι := Measure.sum fun i => ENNReal.ofReal (p.value i) • Measure.dirac i

instance probability : IsProbabilityMeasure (measure p) := by
  constructor
  rw [measure,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg p.pos p.total.summable,p.total.tsum_eq,ENNReal.ofReal_one]

omit [Countable ι] in
theorem sum {f : ι → ℝ} (h : Integrable f (measure p)) :
    HasSum (fun i => p.value i * f i) (∫ i, f i ∂measure p) := by
  have h' := hasSum_integral_measure (μ := fun i =>
    ENNReal.ofReal (p.value i) • Measure.dirac i) h
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (p.pos _),
    smul_eq_mul] at h'
  exact h'

def law (run : ι → Draw) : Law where
  Ω := ι
  μ := measure p
  run := run
  size := measurable_of_countable _
  records i := unit_int (measurable_of_countable _).aemeasurable fun w => (run w).bounded i

include sm
theorem mean {run : ι → Draw} {i : Query} {a : ℝ}
    (ha : HasSum (fun j => p.value j * (run j).read i) a) :
    (law p run).mean i = a :=
  by
    have hj : Integrable (fun j => (run j).read i) (measure p) := (law p run).records i
    exact (sum p hj).unique ha

theorem inverse {run : ι → Draw} {a : ℝ}
    (ha : HasSum (fun j => p.value j * (1/(run j).dim)) a) :
    (law p run).invDim = a :=
  by
    have hj : Integrable (fun j => (1:ℝ)/(run j).dim) (measure p) := (law p run).inv_integrable
    exact (sum p hj).unique ha

theorem tail {run : ι → Draw} {d : ℕ} {a : ℝ}
    (ha : HasSum (fun j => if d ≤ (run j).dim then p.value j else 0) a) :
    (law p run).tail d = a := by
  let s := {j | d ≤ (run j).dim}
  have m : MeasurableSet s := Set.Countable.measurableSet (Set.to_countable _)
  have h := sum p ((integrable_const (1:ℝ)).indicator m)
  rw [show (fun _ : ι => (1:ℝ)) = 1 from rfl,integral_indicator_one m] at h
  change (measure p).real s = a
  apply h.unique
  simpa only [Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply,mul_ite,mul_one,mul_zero,s] using ha

end Mix
end FlagResolution
