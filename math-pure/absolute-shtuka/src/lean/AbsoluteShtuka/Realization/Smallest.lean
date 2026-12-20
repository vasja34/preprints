module

public import AbsoluteShtuka.Realization.Irreducible

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
set_option maxHeartbeats 1700000

def Ω := Domain.reduce omegaPrime

theorem valid : Spec.Axioms (Spec.data Ω) where
  A1 := Spec.analytic Ω.toGaussianGeometry
  A2 := Ω.prod
  A3 := Ω.dense
  A4 := Spec.local_law Ω
  A5 := Spec.product_all Ω
  A6 p := ⟨Spec.analytic (Ω.res p),Ω.rank_red p,Ω.red_step_F p,Ω.red_act p,Ω.red_directSum p,Ω.map_red_le_and_rel_le p⟩
  frobenius := omega_valid

def RationalMinimal (A : ArithmeticGaussianGeometry) : Prop :=
  ∀ V : ∀ i [Fintype i], Set (A.M.Sub i),
    SubBotInfAppData (M:=A.M.toSubmoduleSystem) V →
    (∀ i [Fintype i], RealValuedLattice.rankClosure (L:=A.M.Sub i) (V i) ⊆ V i) →
    A.toGaussianGeometry.stepSubspaces ⊆ V Unit → ∀ i [Fintype i], V i = Set.univ

theorem rational_all (A : ArithmeticGaussianGeometry) : RationalMinimal A := by
  intro V ops close basic i _
  refine Set.eq_univ_of_forall fun X => close i ?_
  intro ε he
  obtain ⟨U,hU,e⟩ := A.dense i X ε he
  exact ⟨U,ops.generated_mem basic hU,e⟩

def SpecialMinimal (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ V : ∀ i [Fintype i], Set ((A.res p).M.Sub i),
    SubmoduleSystem.SubBotInfAppData (M:=(A.res p).M.toSubmoduleSystem) V →
    (∀ i [Fintype i], RealValuedLattice.rankClosure (L:=(A.res p).M.Sub i) (V i) ⊆ V i) →
    (∀ i [Fintype i] (S : A.M.Sub i), A.toGaussianGeometry.IsStepGenerated S → A.red p S ∈ V i) →
    ∀ i [Fintype i], V i = Set.univ

def Smallest (A : ArithmeticGaussianGeometry) : Prop := RationalMinimal A ∧
  ∀ p, Domain.NoSmaller A p ∧ SpecialMinimal A p

theorem smallest : Smallest Ω := ⟨rational_all Ω,fun p => ⟨Domain.minimal_local omegaPrime p,
  finite_inputs p⟩⟩

theorem generated_all (p : Nat.Primes) : Generated Ω p :=
  Domain.preserves _ p (LocalCore.preserves omegaPrime p (generated p))

theorem total : Spec.Axioms (Spec.data Ω) ∧ Smallest Ω ∧
    ∀ p, VectorFrobenius Ω p ∧ Generated Ω p ∧ ¬HasSymmetry Ω p ∧
      ∀ b : SpecializationData Ω.M (Ω.pl p).T, SameCuts Ω b (Ω.specializationData p) → b = Ω.specializationData p :=
  ⟨valid,smallest,fun p => ⟨lift_all p,generated_all p,no_symmetry _ _ (generated_all p),
    fun b => specialise_unique Ω b _⟩⟩

#print axioms Ω
#print axioms rational_all
#print axioms valid
#print axioms smallest
#print axioms generated_all
#print axioms total
end AbsoluteShtuka.Realization
