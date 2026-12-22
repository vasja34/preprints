module

public import UnaryHeights.Comparison.Arity
public import UnaryHeights.Finite.Strip

@[expose] public section

/-! Finite observations require only the local chart and rational term grammar.
No minimality or comparison between systems is assumed. -/
noncomputable section
open ArithmeticProofFramework

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

abbrev MarkedSystem.LocalCore.place := (A.pl p).T

def MinimalSystems.trunc {i : Type} [Fintype i] (n : ℕ) (S : A.M.Sub i) :=
  (MarkedSystem.LocalCore.place A p).subInProof n (A.realize p S)
