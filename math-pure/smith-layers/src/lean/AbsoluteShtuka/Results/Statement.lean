module

public import AbsoluteShtuka.Construction.Specification

@[expose] public section


/-!
Statements for the numerical model in Definitions 5.1–5.3 of ULAM.AI.
The first target requires one witness. The remaining targets quantify
over arithmetic objects independently of the existence construction.
-/

noncomputable section

namespace AbsoluteShtuka

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem

/-- The designated positive-norm path for the single coordinate (0,0). -/
abbrev coordinate : MixedAlphabetIndex := (0, 0)
abbrev path := PartitionPath.F (coordinatePartition ({coordinate} : Finset MixedAlphabetIndex))
abbrev step (A : ArithmeticGaussianGeometry) (b : ℝ) := (A.F path).step b

/-- All the matrices act on one and the same reduction, over the
algebraic closure of the prime field. -/
def ImageRanks (A : ArithmeticGaussianGeometry) : Prop :=
  ∀ (p : Nat.Primes) {I J : Type} [Fintype I] [Fintype J]
    (t : Matrix J I (AlgebraicClosureZMod p)) (S : A.M.Sub I),
    rank (M := (A.res p).M) ((A.red p S).map (t.map fun z => z ^ (p : ℕ))) =
    rank (M := (A.res p).M) ((A.red p S).map t)

/-- Formal construction target before choosing a witness. -/
def Existence : Prop :=
  ∃ A : ArithmeticGaussianGeometry, AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget A) ∧ AbsoluteShtuka.Ranks.FixedRanks A

/-- The three numerical readings at a single threshold. -/
def Readings (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (b r : ℝ) : Prop :=
  rank (M := A.M) (step A b) = r ∧
  (A.pl p).T.localRank (A.realize p (step A b)) = r ∧
  rank (M := (A.res p).M) (A.red p (step A b)) = r

def UniformMass : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ b : ℝ, ∀ A : ArithmeticGaussianGeometry, ∀ p : Nat.Primes, Readings A p b r

/-- Numerical half-mass and algebraically infinite subspaces, in their own fields. -/
def HalfStep (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  Readings A p 0 (1 / 2) ∧
  ¬ FiniteDimensional ℚ (step A 0).1 ∧
  ¬ FiniteDimensional (AlgebraicClosureZMod p) (A.red p (step A 0)).1

end AbsoluteShtuka
