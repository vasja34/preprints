module

-- Rectangular image ranks on reductions of distinguished inputs.
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Ranks
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem
variable (A : ArithmeticGaussianGeometry)

def FixedRanks : Prop :=
  ∀ (p : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : A.M.Sub ι),
    rank (M := (A.res p).M) ((A.red p S).map (t.map fun x => x ^ (p : ℕ))) =
    rank (M := (A.res p).M) ((A.red p S).map t)

end AbsoluteShtuka.Ranks
