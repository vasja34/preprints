-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

def lamBinEntropy (m : ℕ) : ℝ := m * Real.log (2 * m)
def denMatrix {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ := ∏ p : κ × ι, (t p.1 p.2).den
def matrixMapDegreeDefects {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i => ((denMatrix t : ℚ) * t k i).num
def StepLogConditionScalarColumnImage {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop := ∀ k i, |(t k i : ℝ)| ≤ N
def StepLogCondition {L : Type} [CompleteRankLattice L] (y : L2Filtration L) (δ R : ℝ) : Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) : ℝ := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
def atTopElim (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace ArithmeticGaussianGeometry
variable (A : ArithmeticGaussianGeometry)
def scalarColumnImage (ℓ : Nat.Primes) (y z : A.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.realize ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => A.realize ℓ (y.step a ⊓ z.step (c - a)))).toReal
def grpOverPrimes (ℓ : Nat.Primes) {ι : Type} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) : ℝ :=
  (A.pl ℓ).T.limUnderAtTopBoundedDegree (A.realize ℓ S) n.pt.1
def evalDistinctSupp (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (n : A.X ℓ) : ℝ :=
  A.localImageDefect ℓ t S - A.grpOverPrimes ℓ S n + A.grpOverPrimes ℓ (restrictedKernel t S) n + A.grpOverPrimes ℓ (rationalImage t S) n
structure CharZeroInjectiveCondition (A : ArithmeticGaussianGeometry) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  integralIdentity : ∀ ℓ, (A.pl ℓ).integralIdentity (n ℓ) = 0
def logPadicValInt (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) : ℝ :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))
def mvPolynomialIteFalseRify (u : ℤ) (y z : A.M.F) : ℝ := ∑ᶠ ℓ : Nat.Primes, A.logPadicValInt ℓ u y z
structure SupportMonomialDataMatrixDegData (A : ArithmeticGaussianGeometry) (k : ℕ) extends BinaryForms.Data A.M k where
  existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = intMatrixCast ℚ (existsIsUnitFactorial v)
  one : ∀ v, (existsIsUnitFactorial v).det = 1
  fin : ∀ v, A.IsFiniteStepGenerated (z v)
  H : ℕ
  bound : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ H
variable {A}
def SupportMonomialDataMatrixDegData.u {k} (E : SupportMonomialDataMatrixDegData A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.existsIsUnitFactorial v 0 0 * p.1 + E.existsIsUnitFactorial v 0 1 * p.2
def SupportMonomialDataMatrixDegData.ResCondition {k} (E : SupportMonomialDataMatrixDegData A k) (P : Nat.Primes) (E' : BinaryForms.Data (A.res P).M k) : Prop :=
  (∀ v, E'.g v = intMatrixCast _ (E.existsIsUnitFactorial v)) ∧ (∀ v, E'.z v = A.reduceFiltration P (E.z v)) ∧ E'.R = E.R
def CharZeroInjectiveCondition.triv (A : ArithmeticGaussianGeometry) : CharZeroInjectiveCondition A := ⟨∅, fun ℓ => (A.pl ℓ).isUnitIffEval 0, fun ℓ => ((A.pl ℓ).integral_identity_identity 0 0).2.1⟩
end ArithmeticGaussianGeometry

namespace ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
def integralMapDegreeDefect (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (restrictedKernel t S) - d.deg (ArithmeticGaussianGeometry.rationalImage t S) + A.globalImageDefect t S
def rationalMapDegreeDefect (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.integralMapDegreeDefect S (matrixMapDegreeDefects t) - FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log (denMatrix t)
def supportGtLog (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.rationalMapDegreeDefect (S₀ ⊓ S.comap t) t
def _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.subScalarColumnImage (z : A.M.F) (R : ℕ) : A.M.Sub (Fin (2 * R + 1)) :=
  BinaryForms.piSubspace fun i => z.step (((i : ℕ) : ℝ) - R)
def _root_.ArithmeticProofFramework.matrixScalarColumnImage (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i => x ^ (((i : ℕ) : ℤ) - R)
def logBoundScalarColumnImage (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.supportGtLog (subScalarColumnImage z R) (matrixScalarColumnImage x R) (y.step i) -
    FiniteMassSubmoduleSystem.rank (y.step i) * (z.firstMoment * Real.log |(x : ℝ)|))
def degSupp (ν : CharZeroInjectiveCondition A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.grpOverPrimes ℓ S (ν.n ℓ)
def suppLog (ν : CharZeroInjectiveCondition A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
def primesLog (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.scalarColumnImage ℓ y z

variable (C : ℝ)

def InlBoundCondition : Prop := ∀ (x : PartitionPath MixedAlphabetIndex) δ θ (h : 0 < δ) (a : ℝ≥0), x.IsFinitelySupportedFiltration →
  A.IsFiniteStepGenerated (((A.F x).discretize δ θ h).truncate a) ∧ d.D (((A.F x).discretize δ θ h).truncate a) ≤ C * (radius (A.F x) + δ)

def LogPrimesLogCondition : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.IsFiniteStepGenerated y → A.IsFiniteStepGenerated z → StepLogCondition y δ R → StepLogCondition z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.primesLog y z

def SubgroupEquivPrimesCondition : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset MixedAlphabetIndex) (g : renamingGroup MixedAlphabetIndex) (ν : CharZeroInjectiveCondition A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) L2Point.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y R → -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.shiftByNegFirstMoment + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

def IsCoprimeLogCondition : Prop := ∀ {k} (E : SupportMonomialDataMatrixDegData A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.SubalgebraMvPolynomial (atTopElim p) →
  d.D (E.ringHomBound (atTopElim p)) ≤ ∑ v, d.D (E.z v) + E.sumR ^ 2 * ht p + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)

def _root_.ArithmeticProofFramework.logMapDegreeDefects (C : ℝ) (k R H : ℕ) : ℝ :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

def IsCoprimeSuppCondition : Prop :=
  ∀ {k} (E : SupportMonomialDataMatrixDegData A k) (R : ℕ) (p : ℤ × ℤ) (ν : CharZeroInjectiveCondition A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.SubalgebraMvPolynomial (atTopElim p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ^ 2 - ∑ v, d.suppLog ν (E.z v) - logMapDegreeDefects C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.mvPolynomialIteFalseRify (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) - d.suppLog ν (E.ringHomBound (atTopElim p))) ∧
    (∀ v, A.mvPolynomialIteFalseRify (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) ≤
      ht p * radius (E.z v).shiftByNegFirstMoment * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment + logMapDegreeDefects C k R E.H) ∧
    ∀ v₀, E.existsIsUnitFactorial v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ^ 2 - ∑ v, d.suppLog ν (E.z v) - logMapDegreeDefects C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.mvPolynomialIteFalseRify (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) +
        d.logBoundScalarColumnImage (E.ringHomBound (atTopElim p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.suppLog ν (E.ringHomBound (atTopElim p))

def EvalPrimesCondition : Prop := ∀ {k} (E : SupportMonomialDataMatrixDegData A k), ∃ evalBetweenIsFiniteMeasure : Nat.Primes → ℝ, (∀ P, 0 ≤ evalBetweenIsFiniteMeasure P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, evalBetweenIsFiniteMeasure P * Real.log P ≤
    2 * E.sumR * (∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR))) ∧
  ∀ P (E' : BinaryForms.Data (A.res P).M k), E.ResCondition P E' →
    (∀ (p : ℚ × ℚ) (p' : AlgebraicClosureZMod P × AlgebraicClosureZMod P), p ≠ 0 → p' ≠ 0 →
      radius ((E'.h (A.res P).mass).fiber p') ^ 2 = radius ((E.h A.mass).fiber p) ^ 2 + 2 * evalBetweenIsFiniteMeasure P) ∧
    ∀ p : ℤ × ℤ, E'.SubalgebraMvPolynomial (p.1, p.2) →
      dist (A.reduceFiltration P (E.ringHomBound (atTopElim p))) (E'.ringHomBound (p.1, p.2)) ^ 2 ≤ 4 * E.sumR * evalBetweenIsFiniteMeasure P

def logScalarColumnImage {k} (E : SupportMonomialDataMatrixDegData A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.sumR + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.sumR + 1) ^ 2 * (Real.log (2 * E.H * (E.sumR + 1)) + ht p))

def IsCoprimeMassCondition : Prop := ∀ {k} (E : SupportMonomialDataMatrixDegData A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.IsFiniteStepGenerated ((E.h A.mass).fiber (atTopElim p)) ∧ d.D ((E.h A.mass).fiber (atTopElim p)) ≤ d.logScalarColumnImage C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.logScalarColumnImage C E p) ∧
    ∀ P (E' : BinaryForms.Data (A.res P).M k), E.ResCondition P E' →
      dist (A.reduceFiltration P ((E.h A.mass).fiber (atTopElim p))) ((E'.h (A.res P).mass).fiber (p.1, p.2)) ^ 2 ≤ 4 * E.sumR * err P

def PrimesLogConditionScalarColumnImage : Prop := ∀ {k} (E : SupportMonomialDataMatrixDegData A k), E.SubalgebraMvPolynomial (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.SubalgebraMvPolynomial (u, 1) → A.IsFiniteStepGenerated z' → BinaryForms.IsIntegerStepWithin z' R' →
    padicValInt ℓ u * ((E.h A.mass).matrixLimUnder 1 z' R' - z'.firstMoment * ∑ v, (E.z v).firstMoment) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.ringHomBound (u, 1)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z'))

def SupportMonomialDataCondition : Prop :=
  ∀ (a b c : ℕ) (E : BinaryForms.Data A.M 4) (R₀ R₁ : ℕ) (ν : CharZeroInjectiveCondition A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.IsFiniteStepGenerated (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.suppLog ν (E.z 3) + A.mvPolynomialIteFalseRify a (E.z 3) (E.z 0) + A.mvPolynomialIteFalseRify b (E.z 3) (E.z 1) + A.mvPolynomialIteFalseRify c (E.z 3) (E.z 2) +
        d.logBoundScalarColumnImage (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * radius (E.z 3).shiftByNegFirstMoment * radius (E.ringHomBound (1, -1)).shiftByNegFirstMoment + 9 * R₁ ^ 2 * Real.log c +
        (d.suppLog ν (E.z 0) + d.suppLog ν (E.z 1) + d.suppLog ν (E.z 2)) - d.suppLog ν (E.ringHomBound (1, -1)) +
        C * E.sumR ^ 3 * Real.log (2 * E.sumR)

structure NumberFieldAlgebraMapCondition : Prop where
  nonneg : 0 ≤ C
  filterLocal : d.InlBoundCondition C
  box : d.LogPrimesLogCondition C
  clsSubgroupEquivPrimesCondition : d.SubgroupEquivPrimesCondition C
  clsInProof : d.IsCoprimeLogCondition C
  clsScalarColumnImage : d.IsCoprimeSuppCondition C
  goodReduction : d.EvalPrimesCondition C
  node : d.IsCoprimeMassCondition C
  stepBoundScalarColumnImage : d.PrimesLogConditionScalarColumnImage C
  clsMapDegreeDefects : d.SupportMonomialDataCondition C

def _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.SubmoduleSubmoduleConditionConditionScalarColumnImage (A : ArithmeticGaussianGeometry) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.IsFiniteStepGenerated (y J) ∧ BinaryForms.IsIntegerStepWithin (y J) (c * lam J)

structure UltrafilterLamPlaceClsData (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : CompleteRankLattice 𝔏]
  v : GeometryPlace 𝔏
  cls : (ℕ → A.M.F) → L2Filtration 𝔏
  mv : (ℕ → renamingGroup MixedAlphabetIndex) →* (v.T.toLatticeSystem.X ≃ᵢ v.T.toLatticeSystem.X)
  subsemiringDepMemOfEqOfMemMem : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  hIntegralIdentityIdentity : ∀ g n, v.integralIdentity (mv g n) = v.integralIdentity n
  oIdentity : ∀ g, mv g L2Point.o = L2Point.o
  tendstoGtMatrixScalarColumnImage : ∀ c y z, A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c y → A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c z →
    Tendsto (fun J => conePairing (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (conePairing (cls y) (cls z)))
  tendstoGtLamScalarColumnImage : ∀ c y, A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c y → Tendsto (fun J => (y J).firstMoment / lam J) 𝒰 (𝓝 (cls y).firstMoment)
  idealInclusionIdentityScalarColumnImage : ∀ c y z, A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c y → A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c z → cls (fun J => y J ⊞₂ z J) = cls y ⊞₂ cls z
  tendstoGtDistScalarColumnImage : ∀ c y z (ξ : ℝ≥0), A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c y → A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  artinLSeriesEq : ∀ c y (g : ℕ → renamingGroup MixedAlphabetIndex), A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c y →
    v.isUnitIffEval (cls fun J => A.toGaussianGeometry.actFiltration (g J) (y J)) = mv g (v.isUnitIffEval (cls y))
  sumCongrEq : ∀ c y (g : ℕ → renamingGroup MixedAlphabetIndex) n, A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c y →
    v.b (cls fun J => A.toGaussianGeometry.actFiltration (g J) (y J)) (mv g n) = v.b (cls y) n
  naturalScalarColumnImage : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.IsFiniteStepGenerated (y J) ∧ A.IsFiniteStepGenerated (z J) ∧ BinaryForms.IsIntegerStepWithin (y J) (R' J) ∧ BinaryForms.IsIntegerStepWithin (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.logBoundScalarColumnImage (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.isUnitIffEval (ξ • cls z))))
  lamScalarColumnImage : ∀ c y z (κ : ℝ), A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c y → A.SubmoduleSubmoduleConditionConditionScalarColumnImage lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.integralIdentity n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] UltrafilterLamPlaceClsData.rk

end ArakelovDegree
end ArithmeticProofFramework
