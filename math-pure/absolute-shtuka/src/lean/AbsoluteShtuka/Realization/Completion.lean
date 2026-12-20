module

public import AbsoluteShtuka.Realization.Frobenius

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Ranks.Query
open ArithmeticProofFramework UniformSpace

theorem extend {X : Type*} [MetricSpace X] [LE X] (f : X ≃o X) (hf : Isometry f) :
    ∃! g : Completion X → Completion X,
      Isometry g ∧ Function.Surjective g ∧ ∀ x : X, g x = (f x : Completion X) := by
  have hi : Isometry f.symm := Isometry.of_dist_eq fun x y => by
    rw [← hf.dist_eq (f.symm x) (f.symm y), f.apply_symm_apply, f.apply_symm_apply]
  have comp : Completion.map f ∘ Completion.map f.symm = id := by
    rw [Completion.map_comp hf.uniformContinuous hi.uniformContinuous,
      show (f ∘ f.symm : X → X) = id from funext f.apply_symm_apply, Completion.map_id]
  refine ⟨Completion.map f, ⟨hf.completion_map, fun y =>
    ⟨Completion.map f.symm y, congrFun comp y⟩, Completion.map_coe hf.uniformContinuous⟩, ?_⟩
  intro g hg
  exact Completion.ext hg.1.continuous hf.completion_map.continuous fun x =>
    (hg.2.2 x).trans (Completion.map_coe hf.uniformContinuous x).symm

attribute [local instance] RealValuedLattice.metricSpaceInProof

variable {A : ArithmeticGaussianGeometry} (h : FixedRanks A) (p : Nat.Primes) (κ : Type) [Fintype κ]
include h in
theorem completed_action :
    ∃! g : Completion (Core A p κ) → Completion (Core A p κ),
      Isometry g ∧ Function.Surjective g ∧
      ∀ q : Query A p κ, g (point q) = (point q.twist : Completion (Core A p κ)) := by
  obtain ⟨f, e, _⟩ := action (κ := κ) (p := p) h
  have hf : Isometry f := by
    refine Isometry.of_dist_eq fun x y => ?_
    obtain ⟨q,rfl⟩ := presentation x
    obtain ⟨r,rfl⟩ := presentation y
    rw [e, e]
    exact distance h q r
  obtain ⟨g, hg, unique⟩ := extend f hf
  refine ⟨g, ⟨hg.1, hg.2.1, fun q => by rw [hg.2.2, e]⟩, ?_⟩
  intro k hk
  refine unique k ⟨hk.1,hk.2.1,?_⟩
  intro x
  obtain ⟨q,rfl⟩ := presentation x
  rw [e, hk.2.2]

#print axioms extend
#print axioms completed_action
end AbsoluteShtuka.Ranks.Query
