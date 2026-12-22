module

public import UnaryHeights.Observations.Examples

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

theorem constructed :
    Internal Ωᵤ ∧ Balanced Ωᵤ ∧ code Ωᵤ = code Ω ∧
    (∀ p, (place Ωᵤ p).W = ↥(LocalExtensions.Inside.U (place Ω p))) ∧
    (∀ p, Nontrivial (place Ωᵤ p).W ∧ ∃! _m : Module ℚ (place Ωᵤ p).W, True) ∧
    (∀ B, MinimalSystems.Minimal B →
      ((∃! u, EquivalentAt Ωᵤ (rebuild B) u) ↔ ∀ p, Line Ωᵤ B p)) ∧
    (∀ B, MinimalSystems.Minimal B →
      ((∃! u, EquivalentAt Ωᵤ B u) ↔ (∀ p, Line Ωᵤ B p) ∧ Balanced B)) := by
  obtain ⟨h,t,c,r,b,_,_⟩ := CoveredGeometry.construction
  have v : Internal Ωᵤ := ⟨h,t⟩
  refine ⟨v,b,(original Ω).symm,c,r,fun C m => ?_,fun C m => ?_⟩
  · rw [internal v (CoveredGeometry.arithmetic _ m),← original C,subset]
    exact forall_congr' fun _ => lines.symm
  · rw [direct h.1 m (scalars t),subset]
    exact and_congr (forall_congr' fun _ => lines.symm) Iff.rfl

theorem decisive (m : MinimalSystems.Minimal A) (n : MinimalSystems.Minimal B) :
    ((∃! u, EquivalentAt (rebuild A) (rebuild B) u) ∧ code A = code B) ∨
    ((¬ ∃ u, Embeds (rebuild A) (rebuild B) u) ∧
     (¬ ∃ u, Embeds (rebuild B) (rebuild A) u) ∧
     ∃ p, Apart A B p ∧ Apart B A p) := by
  by_cases h : code A ⊆ code B
  · exact Or.inl ⟨(full m n).mpr h,antichain h⟩
  · obtain ⟨l,x,y⟩ := separate.mp h
    exact Or.inr ⟨(no_map m n).mpr ⟨l,x,y⟩,(no_map n m).mpr ⟨l,y,x⟩,l,x,y⟩

theorem residual (m : MinimalSystems.Minimal A) (n : MinimalSystems.Minimal B) (g : Profiles A B) :
    (¬ ∃ u, Embeds (rebuild A) (rebuild B) u) ↔ ∃ p, Clash A B p ∨ Clash B A p := by
  rw [no_map m n]
  constructor
  · rintro ⟨l,x,_⟩
    exact ⟨l,(first g).mp (apart.mp x)⟩
  · rintro ⟨l,x⟩
    have u := (first g).mpr x
    exact ⟨l,apart.mpr u,apart.mpr (fun v => u (Equal.flip v))⟩

end HeightTest
