module

public import UnaryHeights.Observations.First

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

theorem full (m : MinimalSystems.Minimal A) (n : MinimalSystems.Minimal B) :
    (∃! u, EquivalentAt (rebuild A) (rebuild B) u) ↔ code A ⊆ code B := by
  rw [direct (CoveredGeometry.minimal A m) (CoveredGeometry.minimal B n) (scalars (all_points _)),
    ← original A,← original B,and_iff_left ((balance _).mp (scalars (all_points B)))]

theorem reverse (m : MinimalSystems.Minimal A) (n : MinimalSystems.Minimal B)
    {u : Triple (rebuild A) (rebuild B)} (h : Embeds (rebuild A) (rebuild B) u) :
    EquivalentAt (rebuild A) (rebuild B) u ∧
    ∃! v, EquivalentAt (rebuild B) (rebuild A) v := by
  have f := upgrade (CoveredGeometry.minimal _ m) (CoveredGeometry.minimal _ n) (scalars (all_points A)) h
  have c := from_data (restrict h)
  rw [← original A,← original B] at c
  exact ⟨f,(full n m).mpr c.ge⟩

theorem embedding (m : MinimalSystems.Minimal A) (n : Entire B) :
    (∃! u, Embeds (rebuild A) (rebuild B) u) ↔ code A ⊆ code B :=
  (CoveredGeometry.geometric m B).trans (marked_iff m n)

theorem criterion (m : MinimalSystems.Minimal A) (n : MinimalSystems.Minimal B) :
    (∃! u, EquivalentAt (rebuild A) (rebuild B) u) ↔ ∀ p, Line A B p :=
  (full m n).trans (subset.trans (forall_congr' fun _ => lines.symm))

theorem no_map (m : MinimalSystems.Minimal A) (n : MinimalSystems.Minimal B) :
    (¬ ∃ u, Embeds (rebuild A) (rebuild B) u) ↔ ∃ p, Apart A B p ∧ Apart B A p := by
  rw [← separate,← embedding m n.1.2.1]
  exact not_congr ⟨fun ⟨_,e⟩ => unique_embedding (CoveredGeometry.minimal A m) e,fun h => h.exists⟩

theorem internal (a : Internal A) (b : Internal B) :
    (∃! u, EquivalentAt A B u) ↔ code A ⊆ code B := by
  rw [direct a.1.1 b.1.1 (scalars a.2),and_iff_left ((balance B).mp (scalars b.2))]

theorem stability (m : MinimalSystems.Minimal A) (w : Atlas A) : code (Modify.reduced A w) = code A := by
  obtain ⟨d,_⟩ := CoveredGeometry.compatible A w m
  exact (from_data d).symm

theorem universal_iff :
    (∀ A B, MinimalSystems.Minimal A → MinimalSystems.Minimal B →
      ∃! u, EquivalentAt (rebuild A) (rebuild B) u) ↔
    (∀ A, MinimalSystems.Minimal A → code A = code Ωᵤ) := by
  constructor
  · intro h C c
    exact antichain ((full c CoveredGeometry.witness.1.1.1).mp (h C _ c CoveredGeometry.witness.1.1.1))
  · intro h C D c d
    exact (full c d).mpr ((h C c).trans (h D d).symm).le

end HeightTest
