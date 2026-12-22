module

public import UnaryHeights.Observations.Canonical

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

namespace Depth
abbrev shallow := model (fun _ => 1)
abbrev deep := model (fun _ => 2)

theorem examples :
    MinimalSystems.Result shallow ∧ MinimalSystems.Result deep ∧ code shallow = code deep ∧
    (∀ p (q : Nat.Primes), audit shallow p q.val = audit deep p q.val) ∧
    (∀ p : Nat.Primes, audit shallow p ((p.val ^ 2 : ℕ) : ℤ) = (1,1) ∧
      audit deep p ((p.val ^ 2 : ℕ) : ℤ) = (2,2)) ∧
    (¬ ∃ u, Embeds shallow deep u) ∧ (¬ ∃ u, Embeds deep shallow u) ∧
    (∃! u, EquivalentAt (rebuild shallow) (rebuild deep) u) := by
  have c : code shallow = code deep := (same _).trans (same _).symm
  have d : (fun _ : Nat.Primes => (1 : ℕ)) ≠ (fun _ => 2) :=
    fun h => (by decide : (1 : ℕ) ≠ 2) (congrFun h ⟨2,Nat.prime_two⟩)
  refine ⟨realized _,realized _,c,primes (fun _ => 0) (fun _ => 0) (fun _ => 1),?_,
    forbidden d,forbidden d.symm,(full (certified _) (certified _)).mpr c.le⟩
  intro p
  unfold shallow deep
  rw [powers,powers]
  norm_num

theorem beyond (F : Nat.Primes → Finset ℤ) :
    ∃ C : Profile → ArithmeticGaussianGeometry, (∀ s, MinimalSystems.Result (C s) ∧ code (C s) = code Ωᵤ) ∧
    (∀ s t, (∃! u, EquivalentAt (rebuild (C s)) (rebuild (C t)) u) ∧
      (∀ p (q : Nat.Primes), audit (C s) p q.val = audit (C t) p q.val) ∧
      (∀ p, ∀ n ∈ F p, n ≠ 0 → audit (C s) p n = audit (C t) p n) ∧
      (s ≠ t → ¬ ∃ u, Embeds (C s) (C t) u)) := by
  obtain ⟨b,h⟩ := finite_tests F
  refine ⟨fun s => model (above b s),fun _ => ⟨realized _,same _⟩,fun s t => ?_⟩
  exact ⟨(full (certified _) (certified _)).mpr ((same _).trans (same _).symm).le,
    primes b s t,h s t,fun ne => forbidden (fun e => ne (injective b e))⟩
end Depth

theorem carriers :
    Internal Ωᵤ ∧ Internal Copies.twin ∧ code Ωᵤ = code Copies.twin ∧
    (∃! u, EquivalentAt Ωᵤ Copies.twin u) ∧
    ∀ p, IsEmpty ((place Ωᵤ p).W ≃ (place Copies.twin p).W) := by
  obtain ⟨u,v,e,w⟩ := Copies.counterexample
  exact ⟨u,v,antichain ((internal u v).mp e),e,w⟩

end HeightTest
