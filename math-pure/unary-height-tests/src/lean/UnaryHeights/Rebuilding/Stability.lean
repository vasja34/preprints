module

public import UnaryHeights.Rebuilding.Criterion

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

open RankComparison MinimalSystems
variable (A : ArithmeticGaussianGeometry) (w : Atlas A)

theorem compatible (m : Minimal A) : ∃ d : Data A (Modify.reduced A w), d.Full := by
  choose f g using core_comparison A w m
  have gl : Global A (Modify.reduced A w) (Hom.idImpl _,fun _ => Hom.idImpl _) :=
    (Data.self A).globalLaw
  refine ⟨⟨_,gl,f,fun p => (g p).1,fun p => (g p).2.1,?_⟩,?_⟩
  · intro p i _ X x
    exact ((g p).2.2.1 i _).2.mpr ⟨_,x,rfl⟩
  · intro p i _ Y y
    exact ((g p).2.2.1 i Y).1.mp y

theorem stable (m : Minimal A) :
    Internal (rebuild (Modify.reduced A w)) ∧
    ∃! u, EquivalentAt (rebuild A) (rebuild (Modify.reduced A w)) u := by
  obtain ⟨d,f⟩ := compatible A w m
  have n := Modify.minimal A w m.1
  exact ⟨arithmetic _ n,equivalence m (minimal _ n) d.lifted (d.lifted_full f)
    (scalars (all_points _))⟩

theorem contrast (m : Minimal A) :
    (¬ ∃ u, Embeds A (alternate A) u) ∧
    ∃! u, EquivalentAt (rebuild A) (rebuild (alternate A)) u :=
  ⟨(partners A m).2.2.1,(stable A (foreignPart A (flip A)) m).2⟩

theorem weights (v : Weights) :
    (∃! u, EquivalentAt Ωᵤ (rebuild (family v)) u) ∧
    (∃! u, EquivalentAt Ωᵤ (rebuild (Free.variant v)) u) ∧
    ¬ ∃ u, Embeds Ωᵤ (Free.variant v) u := by
  refine ⟨(stable Ω (foreignPart Ω v) realized).2,(stable Ω (Free.atlas Ω v) realized).2,?_⟩
  rintro ⟨u,e⟩
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have eq := (prices (u.2 p) (place Ωᵤ p).rel (place (Free.variant v) p).rel (e.2 p).2.1 p).2
  have z := ((Free.scalar_law v p p).2.1.symm.trans eq).trans (flat Ωᵤ p (all_points Ω) p).2
  exact one_ne_zero (add_eq_zero.mp z).1

end CoveredGeometry
