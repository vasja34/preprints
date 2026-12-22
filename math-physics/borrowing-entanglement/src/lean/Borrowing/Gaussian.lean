module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Borrowing.Crossings

@[expose] public section

/-! The joint projection law of independent standard Gaussian coordinates. -/
noncomputable section
namespace Borrowing
open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def projectionPair (a b : E) (z : E) : ℝ × ℝ := (⟪z,a⟫,⟪z,b⟫)

def joint (a b : E) := (stdGaussian E).map (projectionPair a b)

omit [FiniteDimensional ℝ E] in
theorem measurable_projectionPair (a b : E) : Measurable (projectionPair a b) := by
  unfold projectionPair
  fun_prop

instance (a b : E) : IsProbabilityMeasure (joint a b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_projectionPair a b).aemeasurable).mpr inferInstance

theorem projection_character (a b : E) (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (joint a b) L = charFun (stdGaussian E) (L (1,0) • a + L (0,1) • b) := by
  rw [charFunDual_apply,joint,integral_map (measurable_projectionPair a b).aemeasurable
    (by fun_prop),charFun_apply]
  have he : ∀ x y : ℝ, L (x,y) = x * L (1,0) + y * L (0,1) := by
    intro x y
    calc
      _ = L (x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ)) := by simp
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  congr 1
  funext z
  rw [projectionPair,he,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    mul_comm (L _),mul_comm (L _)]

theorem gram_law {a b c d : E} (h1 : ⟪a,a⟫ = ⟪c,c⟫) (h2 : ⟪b,b⟫ = ⟪d,d⟫)
    (h3 : ⟪a,b⟫ = ⟪c,d⟫) : joint a b = joint c d := by
  apply Measure.ext_of_charFunDual
  funext L
  have h : ∀ x y : ℝ, ‖x • a + y • b‖ ^ 2 = ‖x • c + y • d‖ ^ 2 := by
    intro x y
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm a b,real_inner_comm c d,h1,h2,h3]
  rw [projection_character,projection_character,charFun_stdGaussian,charFun_stdGaussian]
  simp only [← Complex.ofReal_pow,h]

def sector (t : ℝ) := {z : ℝ × ℝ | t ≤ z.1 ∧ z.2 < t}
def exitMass (a b : E) (t : ℝ) := (joint a b).real (sector t)

theorem measurable_sector (t : ℝ) : MeasurableSet (sector t) :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_snd measurable_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exit_indicator (a b : E) (t : ℝ) :
    (fun z => exitFlag t ⟪z,a⟫ ⟪z,b⟫) = (projectionPair a b ⁻¹' sector t).indicator 1 := by
  funext z
  unfold exitFlag
  split
  next h => exact (Set.indicator_of_mem (show z ∈ projectionPair a b ⁻¹' sector t from h) (1:E → ℝ)).symm
  next h => exact (Set.indicator_of_notMem (show z ∉ projectionPair a b ⁻¹' sector t from h) (1:E → ℝ)).symm

theorem integrable_exit (a b : E) (t : ℝ) :
    Integrable (fun z => exitFlag t ⟪z,a⟫ ⟪z,b⟫) (stdGaussian E) := by
  rw [exit_indicator]
  exact (integrable_const (μ:=stdGaussian E) (1:ℝ)).indicator
    ((measurable_projectionPair a b) (measurable_sector t))

theorem exit_integral (a b : E) (t : ℝ) :
    ∫ z, exitFlag t ⟪z,a⟫ ⟪z,b⟫ ∂stdGaussian E = exitMass a b t := by
  rw [exitMass,joint,measureReal_def,Measure.map_apply (measurable_projectionPair a b)
    (measurable_sector t)]
  rw [exit_indicator]
  exact integral_indicator_one (μ:=stdGaussian E) ((measurable_projectionPair a b) (measurable_sector t))

end Borrowing
