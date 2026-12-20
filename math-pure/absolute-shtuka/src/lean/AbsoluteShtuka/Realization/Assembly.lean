module

-- Existence lemmas for the comparison of realizations.
public import AbsoluteShtuka.Construction.Assembly
public import AbsoluteShtuka.Realization.Generation
public import AbsoluteShtuka.Realization.Completion
public import AbsoluteShtuka.Realization.Product
public import AbsoluteShtuka.Realization.Integral

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Construction
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull

theorem existence : ∃ A : ArithmeticGaussianGeometry, FixedRanks A ∧ ∀ p, Generated A p ∧ ¬HasSymmetry A p :=
  ⟨omega, frobenius, fun p => ⟨generated p, no_symmetry omega p (generated p)⟩⟩

#print axioms assemble
#print axioms raw
#print axioms raw_frobenius
#print axioms omega
#print axioms existence
end AbsoluteShtuka.Construction
