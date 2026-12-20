module

public import AbsoluteShtuka.Realization.IndexLaw

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull

structure Verified (A : ArithmeticGaussianGeometry) : Prop where
  rational : Spec.Dimension A.M.toSubmoduleSystem A.M.rel
  allPlaces : ∀ p, Spec.LocalLaws (A.pl p).T
  special : ∀ p, Spec.Dimension (A.res p).M.toSubmoduleSystem (A.res p).M.rel
  arithmetic : Spec.Axioms (Spec.data A)
  minimal : Smallest A
  vector : ∀ p, VectorFrobenius A p
  generated : ∀ p, Generated A p
  rigid : ∀ p, ¬HasSymmetry A p
  chart : ∀ p, ∀ b : SpecializationData A.M (A.pl p).T, SameCuts A b (A.specializationData p) → b = A.specializationData p

theorem verified : Verified Ω where
  rational := Spec.indices _
  allPlaces _ := Spec.all_scales _
  special _ := Spec.indices _
  arithmetic := total.1
  minimal := total.2.1
  vector p := (total.2.2 p).1
  generated p := (total.2.2 p).2.1
  rigid p := (total.2.2 p).2.2.1
  chart p := (total.2.2 p).2.2.2

theorem minimal_absolute : Verified Ω ∧
    ∀ r : Extensions, FixedRanks (target r) →
      ∃! f : arrows r, Marked r f ∧ ∀ p, Comparison (expand r) p (f p) ∧
        ((∀ i [Fintype i], Function.Bijective ((f p).app i)) ↔ Generated (target r) p) := by
  refine ⟨verified,fun r h => ?_⟩
  obtain ⟨f,m,u⟩ := unique_finite r h
  exact ⟨f,⟨m,automatic r h f m⟩,fun g hg => u g hg.1⟩

theorem exists_minimal : ∃ A, Verified A := ⟨Ω,verified⟩

#print axioms Verified
#print axioms verified
#print axioms minimal_absolute
#print axioms exists_minimal
end AbsoluteShtuka.Realization
