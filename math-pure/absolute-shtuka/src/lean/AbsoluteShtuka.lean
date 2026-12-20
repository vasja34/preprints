module

public import AbsoluteShtuka.Results.Construction
public import AbsoluteShtuka.Results.Correspondence
public import AbsoluteShtuka.Results.Mass
public import AbsoluteShtuka.Results.Measurements
public import AbsoluteShtuka.Results.FieldControl
public import AbsoluteShtuka.Results.Allowance
public import AbsoluteShtuka.Results.ImageGap

@[expose] public section


/-! Main conclusions of the numerical construction. -/
namespace AbsoluteShtuka
open ArithmeticProofFramework

/-- The fixed system supplies both laws and all three readings at once. -/
theorem simultaneous :
    ∃ A : ArithmeticGaussianGeometry, AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget A) ∧ AbsoluteShtuka.Ranks.FixedRanks A ∧
      (∀ p : Nat.Primes, HalfStep A p) ∧
      ∀ r : ℝ, 0 < r → r < 1 → ∃ b : ℝ, ∀ p : Nat.Primes, Readings A p b r := by
  refine ⟨witness, arithmetic, AbsoluteShtuka.Construction.frobenius, half_step witness, ?_⟩
  intro r hr hr'
  obtain ⟨b, hb⟩ := uniform_mass r hr hr'
  exact ⟨b, hb witness⟩

#print axioms exists_arithmetic_shtuka
#print axioms uniform_mass
#print axioms half_step
#print axioms simultaneous
#print axioms FieldControl.four_element_control
#print axioms FieldControl.fixed_line
#print axioms path_variance
#print axioms finite_indices
#print axioms Transport.empty_column
#print axioms Transport.full_row
#print axioms Transport.no_columns
#print axioms Transport.zero_entropy
#print axioms Correspondence.restore_identity
#print axioms Correspondence.recover
#print axioms Correspondence.correspondence
#print axioms Correspondence.marked_correspondence
#print axioms Correspondence.readable_existence
#print axioms Correspondence.uniform_values
#print axioms Correspondence.half_values
#print axioms Allowance.eligible_chain
#print axioms Allowance.cost
#print axioms Allowance.local_zero
#print axioms Allowance.global_zero
#print axioms ImageGap.over_rationals
#print axioms ImageGap.over_residue
#print axioms ImageGap.full_gap
#print axioms ImageGap.half_gap
#print axioms ImageGap.sharp
end AbsoluteShtuka
