module

public import UnaryHeights.Minimality.Irreducible

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem RankConstruction RankConstruction.Hull
open RankComparison MarkedSystem
set_option maxHeartbeats 1700000
variable {A : ArithmeticGaussianGeometry}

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

theorem special_all (h : Certified A) (p : Nat.Primes) : SpecialMinimal A p := by
  intro V ops closed basic
  have red {i} [Fintype i] (S : A.M.Sub i) : A.red p S ∈ V i := by
    apply closed i
    intro ε he
    obtain ⟨U,hU,t⟩ := A.dense i S ε he
    exact ⟨_,basic i U hU,lt_of_le_of_lt
      (RealValuedLattice.rank_distance_map_le (L:=A.M.Sub i) (L':=(A.res p).M.Sub i)
        (A.red p).monotone (A.rank_red p) S U) t⟩
  intro i _
  refine Set.eq_univ_of_forall fun X => closed i ?_
  intro ε he
  obtain ⟨Y,hY,d⟩ := (h.2.2 p).2.1 i X ε he
  obtain ⟨q,rfl⟩ := GaussianModel.eliminate (A:=A) (p:=p)
    (fun x a => (h.2.2 p).1 x a) hY
  exact ⟨_,ops.map q.out (ops.inf (red q.space) (ops.comap q.eqn (ops.bot q.eqs))),d⟩

def Minimal (A : ArithmeticGaussianGeometry) := Certified A ∧ Smallest A

theorem invariant (h : Certified A) : Minimal (Domain.reduce A) := by
  have m : Certified (Domain.reduce A) := by
    refine ⟨IntegralRealization.check_laws _,⟨h.2.1.1,fun p => generated_core ?_ (h.2.2 p).1⟩,
      fun p => ⟨(h.2.2 p).1,?_,(h.2.2 p).2.2.1,IntegralRealization.lift_unique _ p⟩⟩
    all_goals exact Domain.preserves _ p (LocalCore.preserves A p (h.2.2 p).2.1)
  exact ⟨m,rational_all _,fun p => ⟨Domain.minimal_local A p,special_all m p⟩⟩

theorem unchanged (A : ArithmeticGaussianGeometry) : Spectrum A (Domain.reduce A) := by
  intro p q r
  unfold RankComparison.read
  rw [← IntegralRealization.forced,← IntegralRealization.forced,← IntegralRealization.forced,← IntegralRealization.forced]
  exact id

abbrev Ω := Domain.reduce RankComparison.omega
-- Keep the local model literally fixed when changing the special vector carriers.
abbrev Ψ : ArithmeticGaussianGeometry := { Ω with
  res := RankComparison.other.res
  red := RankComparison.other.red
  rank_red := RankComparison.other.rank_red
  red_step_F := RankComparison.other.red_step_F
  red_act := RankComparison.other.red_act
  red_directSum := RankComparison.other.red_directSum
  map_red_le_and_rel_le := RankComparison.other.map_red_le_and_rel_le }

theorem realized : Minimal Ω := invariant certified
theorem second : Minimal Ψ := by
  have gen (p : Nat.Primes) : Generated Ψ p := by
    let f : RankConstruction.Hull.Arrow RankComparison.other Ψ p := Hom.idImpl _
    refine transports (f:=f) ?_ (fun _ _ x => ⟨x,rfl⟩) (certified_other.2.2 p).2.1
    exact ⟨fun _ _ _ => rfl,fun _ _ s => ⟨s,rfl⟩,fun x a => ⟨x,a,rfl⟩,
      fun g => ⟨g,fun _ _ _ => rfl⟩⟩
  have c : Certified Ψ :=
    ⟨IntegralRealization.check_laws _,⟨certified_other.2.1.1,fun p => generated_core (gen p) (normalized_other p)⟩,
      fun p => ⟨normalized_other p,gen p,(certified_other.2.2 p).2.2.1,IntegralRealization.lift_unique _ p⟩⟩
  refine ⟨c,rational_all _,fun p => ⟨⟨?_,(realized.2.2 p).1.2⟩,special_all c p⟩⟩
  intro R i _
  let Q : LocalCore.Allowed Ω p := ⟨R.toPair,R.points,R.action⟩
  exact (realized.2.2 p).1.1 Q i
theorem alternatives :
    Minimal Ω ∧ Minimal Ψ ∧ (∃! u, Global Ω Ψ u) ∧
    ∀ p, ∀ f : (Ω.res p).M.W → (Ψ.res p).M.W, ¬ Function.Surjective f := by
  have same : Spectrum Ω Ψ := fun _ _ _ => id
  exact ⟨realized,second,(global_iff realized.1.2.1 second.1.2.1).mp same,RankComparison.two.2.2.2⟩

end MinimalSystems
