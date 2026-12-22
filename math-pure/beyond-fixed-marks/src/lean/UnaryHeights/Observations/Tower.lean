module

public import UnaryHeights.Observations.Augment

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]
namespace Depth
open LocalExtensions

abbrev Profile := Nat.Primes → ℕ
variable (s : Profile) (p : Nat.Primes)
abbrev chosen := augment (place Ωᵤ p) (layer (place Ωᵤ p) (s p))

def scheme : Atlas Ωᵤ where
  N l := (chosen s l).choose
  f l := Classical.choice (chosen s l).choose_spec.1

def model := Modify.reduced Ωᵤ (scheme s)

theorem certified : MinimalSystems.Minimal (model s) :=
  Modify.minimal Ωᵤ (scheme s) CoveredGeometry.witness.1.1.1.1

theorem realized : MinimalSystems.Result (model s) := MinimalSystems.complete (certified s)

theorem same : code (model s) = code Ωᵤ := by
  obtain ⟨d,_⟩ := CoveredGeometry.compatible Ωᵤ (scheme s) CoveredGeometry.witness.1.1.1
  exact (from_data d).symm

theorem formula {n : ℤ} (h : n ≠ 0) :
    audit (model s) p n =
      (↑(min (padicValInt p.val n) (s p) : ℕ),↑(min (padicValInt p.val n) (s p) : ℕ)) := by
  have v := vanishes (A:=Ωᵤ) (scalars CoveredGeometry.witness.1.2) p h
  unfold audit at v
  unfold model
  rw [after]
  change record (chosen s p).choose.toMeasuredSubmoduleSystem n = _
  rw [(chosen s p).choose_spec.2 n,v]
  have z := costs (s p) Ωᵤ p h
  exact (zero_add (record (layer (place Ωᵤ p) (s p)) n)).trans (Prod.ext z.1 z.2)

theorem powers (k : ℕ) : audit (model s) p ((p.val ^ k : ℕ) : ℤ) =
    (↑(min k (s p) : ℕ),↑(min k (s p) : ℕ)) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  rw [formula s p (Int.natCast_ne_zero.mpr (pow_ne_zero _ p.property.ne_zero)),
    padicValInt.of_nat,Nat.multiplicity_prime_pow]

theorem comparison : ∃! u, EquivalentAt (rebuild (model s)) (rebuild Ωᵤ) u := by
  have n := CoveredGeometry.minimal Ωᵤ CoveredGeometry.witness.1.1.1
  apply (direct (CoveredGeometry.minimal _ (certified s)) n (scalars (all_points _))).mpr
  rw [← original,← original,same]
  exact ⟨Set.Subset.rfl,(balance _).mp (scalars (all_points _))⟩
end Depth

end HeightTest
