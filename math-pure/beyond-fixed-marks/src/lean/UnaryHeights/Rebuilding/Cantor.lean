module

public import UnaryHeights.Rebuilding.Inflate

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

open MinimalSystems
namespace Copies
variable (A : ArithmeticGaussianGeometry) (X : Nat.Primes → Type)

theorem unbounded (m : Minimal A) :
    Internal (large A X) ∧
    (∃! u, EquivalentAt (rebuild A) (large A X) u) ∧
    ∀ p, ∀ g : (place (large A X) p).W → X p, ¬ Function.Injective g := by
  have n := Modify.minimal A (layers A X) m.1
  obtain ⟨d,f⟩ := compatible A (layers A X) m
  exact ⟨⟨MinimalSystems.complete n,all A X m⟩,
    equivalence m n d f (scalars (all A X m)),bigger A X⟩

abbrev twin := large Ω (fun p => (place Ωᵤ p).W)

theorem counterexample :
    Internal Ωᵤ ∧ Internal twin ∧
    (∃! u, EquivalentAt Ωᵤ twin u) ∧
    ∀ p, IsEmpty ((place Ωᵤ p).W ≃ (place twin p).W) := by
  obtain ⟨t,e,g⟩ := unbounded Ω (fun p => (place Ωᵤ p).W) realized
  exact ⟨witness.1,t,e,fun p => ⟨fun a => g p a.symm a.symm.injective⟩⟩

theorem no_carrier :
    ¬ ∃ A : ArithmeticGaussianGeometry, ∀ B, Internal B → (∃! u, EquivalentAt Ωᵤ B u) →
      ∀ p, Nonempty ((place B p).W ↪ (place A p).W) := by
  rintro ⟨B,h⟩
  obtain ⟨t,e,g⟩ := unbounded Ω (fun p => (place B p).W) realized
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨f⟩ := h _ t e p
  exact g p f f.injective

theorem movable (p : Nat.Primes) :
    ∃ a : (place twin p).W ≃+ (place twin p).W,
      (∃ x, a x ≠ x) ∧ ∀ i [Fintype i] (X : (place twin p).Sub i) (v : i → (place twin p).W),
        (a ∘ v) ∈ X.val ↔ v ∈ X.val := by
  have nt := (rational twin p counterexample.2.1.2).1
  obtain ⟨x,hx⟩ := exists_ne (0 : (place twin p).W)
  refine ⟨AddEquiv.neg _,⟨x,?_⟩,?_⟩
  · intro e
    change -x = x at e
    have z : (2 : ℤ) • x = 0 := by rw [two_zsmul,← neg_eq_iff_add_eq_zero];exact e
    exact hx ((scalars counterexample.2.1.2 p 2 (by decide)).1 (z.trans (smul_zero _).symm))
  · intro i _ Y v
    change -v ∈ Y.val ↔ _
    exact Y.val.neg_mem_iff

end Copies

end CoveredGeometry
