module

public import UnaryHeights.Rebuilding.Descent

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

open RankComparison MinimalSystems

theorem construction :
    Result Ωᵤ ∧ Exhaustive Ωᵤ ∧
    (∀ p, (place Ωᵤ p).W = ↥(Inside.U (place Ω p))) ∧
    (∀ p, Nontrivial (place Ωᵤ p).W ∧ ∃! _m : Module ℚ (place Ωᵤ p).W, True) ∧
    Balanced Ωᵤ ∧ (∃! z, Global Ω Ωᵤ z) ∧
    (∃! u, EquivalentAt (rebuild Ωᵤ) Ωᵤ u) :=
  ⟨witness.1.1,witness.1.2,carrier Ω,fun p => rational _ p witness.1.2,
    fun p => flat _ p witness.1.2,witness.2,idempotent realized⟩

theorem characterization (B : ArithmeticGaussianGeometry) :
    (∃! u, Embeds Ωᵤ B u) ↔ Nonempty (Data Ω B) ∧ Balanced B :=
  (criterion realized).trans (and_congr_right fun _ => balance B)

theorem exact_boundary {A : ArithmeticGaussianGeometry} (m : Minimal A) :
    ((∃! u, EquivalentAt (rebuild A) A u) ↔ ∀ p, Seen (place A p)) ∧
    ((∀ p, Seen (place A p)) ↔ Balanced A) ∧ (Balanced A ↔ Divisible A) :=
  ⟨(own_iff m).trans ((balance A).trans (observable m)),(observable m).symm,(balance A).symm⟩

theorem geometric {A : ArithmeticGaussianGeometry} (m : Minimal A) (B : ArithmeticGaussianGeometry) :
    (∃! u, Embeds (rebuild A) (rebuild B) u) ↔ Nonempty (Data A B) := by
  rw [criterion m,and_iff_left (show Divisible (rebuild B) from scalars (all_points B))]
  exact ⟨fun ⟨d⟩ => ⟨d.descend⟩,fun ⟨d⟩ => ⟨d.lifted⟩⟩

theorem comparison (A : ArithmeticGaussianGeometry) (m : Minimal A) (w : Atlas A) :
    Internal (rebuild A) ∧ Internal (rebuild (Modify.reduced A w)) ∧
    ∃! u, EquivalentAt (rebuild A) (rebuild (Modify.reduced A w)) u :=
  ⟨arithmetic A m,stable A w m⟩

theorem limit :
    (¬ ∃ A : ArithmeticGaussianGeometry, ∀ B, LocalExtensions.Class B → LocalExtensions.Arrow A B) ∧
    (¬ ∃ A : ArithmeticGaussianGeometry, ∀ B, Internal B → (∃! u, EquivalentAt Ωᵤ B u) →
      ∀ p, Nonempty ((place B p).W ↪ (place A p).W)) :=
  ⟨no_universal.1,Copies.no_carrier⟩

end CoveredGeometry
