module

public import AbsoluteShtuka.Realization.CutRigidity

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
open AbsoluteShtuka.Construction (System)

def Initial : Prop := ∀ r : System, FixedRanks (AbsoluteShtuka.Construction.model r) →
  ∃! f : ∀ p : Nat.Primes, Arrow omegaPrime (AbsoluteShtuka.Construction.model r) p,
    ∀ p, Comparison r p (f p)

def Minimal : Prop := ∀ p : Nat.Primes,
  ∀ V : ∀ i [Fintype i], Set (Bundle p i),
    SubmoduleSystem.SubBotInfAppData (M:=(omegaPrime.res p).M.toSubmoduleSystem) V →
    (∀ i [Fintype i], RealValuedLattice.rankClosure (L:=Bundle p i) (V i) ⊆ V i) →
    (∀ i [Fintype i] (S : omegaPrime.M.Sub i), omegaPrime.toGaussianGeometry.IsStepGenerated S →
      omegaPrime.red p S ∈ V i) → ∀ i [Fintype i], V i = Set.univ

def UniqueCharts : Prop := ∀ p : Nat.Primes, ∀ b : SpecializationData omegaPrime.M (omegaPrime.pl p).T,
  SameCuts omegaPrime b (omegaPrime.specializationData p) → b = omegaPrime.specializationData p

theorem absolute :
    Spec.Axioms (Spec.data omegaPrime) ∧ Minimal ∧ Initial ∧ UniqueCharts ∧
    (∀ p : Nat.Primes, VectorFrobenius omegaPrime p ∧ Generated omegaPrime p) ∧
    (∀ r : System, FixedRanks (AbsoluteShtuka.Construction.model r) →
      ((∀ p : Nat.Primes, Generated (AbsoluteShtuka.Construction.model r) p) ↔
        ∃! f : ∀ p : Nat.Primes, Arrow omegaPrime (AbsoluteShtuka.Construction.model r) p,
          ∀ p, Comparison r p (f p) ∧ ∀ i [Fintype i], Function.Bijective ((f p).app i))) :=
  ⟨Spec.certified,finite_inputs,all_primes,fun _ _ => specialise_unique _ _ _,
    fun p => ⟨lift_all p,generated p⟩,minimal_isomorphism⟩

#print axioms omegaPrime
#print axioms absolute
end AbsoluteShtuka.Realization
