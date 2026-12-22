-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

structure Data (M : FiniteMassSubmoduleSystem.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  pairwise_point_ne : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, IsIntegerStepWithin (z v) (R v)

namespace Data
variable {k : ℕ} (D : Data M k)
def sumR : ℕ := ∑ v, D.R v
def natDegreeNeEval (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def SubalgebraMvPolynomial (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.natDegreeNeEval v p ≠ 0
def sections (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (piSubspace fun j : Fin e => (D.z v).step (D.R v - j)).map (symPowMatrix (D.g v) e)
def generatedSections (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.sections e).map (polyMulMatrix (X ^ (i : ℕ)) e e')
def vanishingPoly : K[X] := ∏ v, rowPolynomial (D.g v) 0 ^ (2 * D.R v)
def saturatedHullFamily (e : ℕ) : GradedFamily M := fun e' =>
  (D.generatedSections (min e (2 * D.sumR + 1)) (e' + 2 * D.sumR)).comap (polyMulMatrix D.vanishingPoly e' (e' + 2 * D.sumR))
def matrixZMod (e : ℕ) : ℝ := FiniteMassSubmoduleSystem.rank (D.sections e) - FiniteMassSubmoduleSystem.rank (D.sections (e - 1))
def sectionCoeffCountAt (a : ℝ) : ℕ := ((D.sumR : ℤ) - ⌈a⌉ + 1).toNat

def matrixData (𝔟 : SaturatedFamily M) : ℝ := ∑ v, 𝔟.matrixLimUnder (D.g v) (D.z v) (D.R v) - 𝔟.degree
def totalDegreeTopCondition (c : SaturatedFiltration M) : ℝ := ∑ v, c.matrixLimUnder (D.g v) (D.z v) (D.R v) - c.ringHomEqSupport
end Data
end BinaryForms
end ArithmeticProofFramework
