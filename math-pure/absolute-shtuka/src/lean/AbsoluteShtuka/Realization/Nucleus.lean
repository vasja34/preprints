module

-- Common input to the two constructions.
public import AbsoluteShtuka.Realization.Assembly

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization
open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull ArithmeticProofFramework
abbrev Path := PartitionPath MixedAlphabetIndex
abbrev canon := AbsoluteShtuka.Construction.omega
theorem canon_rank : FixedRanks canon := AbsoluteShtuka.Construction.frobenius
theorem canon_dense (p : Nat.Primes) : Generated canon p := AbsoluteShtuka.Construction.generated p
theorem normalized_step (p : Nat.Primes) (x : Path) (a : ℝ) :
    ((canon.res p).F x).step a = canon.red p ((canon.F x).step a) :=
  (AbsoluteShtuka.Construction.all_steps p x a).symm

#print axioms canon_rank
#print axioms normalized_step
end AbsoluteShtuka.Realization
