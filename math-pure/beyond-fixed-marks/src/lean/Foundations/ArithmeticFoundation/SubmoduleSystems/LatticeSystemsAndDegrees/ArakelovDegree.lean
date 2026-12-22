-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

def maxEntryNatAbs {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
def projLeftMatrix (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
def inclRightMatrix (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
def reindexMatrix (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
def logRowSupportCost {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace ArithmeticGaussianGeometry
variable (A : ArithmeticGaussianGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]
def localImageDefectENNReal (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.realize ℓ (S.map (intMatrixCast ℚ t))) ((A.realize ℓ S).map t)
def globalImageDefectENNReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.localImageDefectENNReal ℓ t S
def localJoinDefect (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.realize ℓ (S ⊔ S')) (A.realize ℓ S ⊔ A.realize ℓ S')).toReal
variable {A}
abbrev rationalImage (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := SubmoduleSystem.Sub.map (intMatrixCast ℚ t) S
abbrev restrictedKernel (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := SubmoduleSystem.Sub.comap (intMatrixCast ℚ (inclRightMatrix ι κ)) S
abbrev firstProjection (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := SubmoduleSystem.Sub.map (intMatrixCast ℚ (projLeftMatrix ι κ)) S
abbrev reindexSubspace (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := SubmoduleSystem.Sub.map (reindexMatrix ℚ e) S
abbrev directSumSubspace (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := SubmoduleSystem.Sub.directSum S S'
abbrev existsMatrixDiagonal (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := SubmoduleSystem.Sub.pi fun _ : Fin n => S
end ArithmeticGaussianGeometry

open ArithmeticGaussianGeometry in
structure ArakelovDegree (A : ArithmeticGaussianGeometry) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsStepGenerated S → A.globalImageDefectENNReal t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.IsStepGenerated S → deg S ≤ 0
  directSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.IsStepGenerated S → A.IsStepGenerated S' →
    deg (directSumSubspace S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.IsStepGenerated S → deg (reindexSubspace e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.IsStepGenerated S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.stepSubspaces, -Real.binEntropy (FiniteMassSubmoduleSystem.rank U) ≤ deg U
  rationalImage : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsStepGenerated S →
    Function.Injective g.mulVec →
    deg S + A.globalImageDefect g S - FiniteMassSubmoduleSystem.rank S * Real.log (maxEntryNatAbs g) - logRowSupportCost g ≤ deg (ArithmeticGaussianGeometry.rationalImage g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.IsStepGenerated S →
    deg S + A.globalImageDefect (projLeftMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (firstProjection S)

end ArithmeticProofFramework
