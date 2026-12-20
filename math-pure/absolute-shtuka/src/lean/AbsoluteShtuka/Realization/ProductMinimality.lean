module

public import AbsoluteShtuka.Realization.ProductCarrier

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization.Carriers
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
set_option maxHeartbeats 1400000

theorem generation {A : ArithmeticGaussianGeometry} (p : Nat.Primes) (gen : Generated A p)
    (agreement : ∀ x a, A.red p ((A.F x).step a) = ((A.res p).F x).step a) :
    SpecialMinimal A p := by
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
  obtain ⟨Y,hY,d⟩ := gen i X ε he
  obtain ⟨q,rfl⟩ := AbsoluteShtuka.Construction.eliminate (A:=A) (p:=p) agreement hY
  exact ⟨_,ops.map q.out (ops.inf (red q.space) (ops.comap q.eqn (ops.bot q.eqs))),d⟩

theorem unchanged (p : Nat.Primes) : Domain.NoSmaller larger p := by
  refine ⟨fun R i _ => ?_,(smallest.2 p).1.2⟩
  let U : LocalCore.Allowed Ω p :=
    { toPair := R.toPair, points := R.points, action := R.action }
  exact (smallest.2 p).1.1 U i

theorem other : Verified larger where
  rational := verified.rational
  allPlaces := verified.allPlaces
  special _ := Spec.indices _
  arithmetic := {
    A1 := Spec.analytic larger.toGaussianGeometry
    A2 := larger.prod
    A3 := larger.dense
    A4 := Spec.local_law larger
    A5 := Spec.product_all larger
    A6 := fun p => ⟨Spec.analytic (larger.res p),larger.rank_red p,larger.red_step_F p,
      larger.red_act p,larger.red_directSum p,larger.map_red_le_and_rel_le p⟩
    frobenius := omega_valid }
  minimal := ⟨rational_all larger,fun p => ⟨unchanged p,
    generation p (dense_large p) (fun x a => congrArg ((forward p).app Unit) (all_cuts p x a).symm)⟩⟩
  vector := vector
  generated := dense_large
  rigid p := no_symmetry _ _ (dense_large p)
  chart _ b := specialise_unique larger b _

theorem two_minimal :
    Verified Ω ∧ Verified larger ∧ Ω.toGaussianGeometry = larger.toGaussianGeometry ∧ Ω.pl = larger.pl ∧
    ∀ p : Nat.Primes, Covers Ω larger p ∧ Covers larger Ω p ∧
      ∀ f : (Ω.res p).M.W → (larger.res p).M.W, ¬ Function.Surjective f :=
  ⟨verified,other,rfl,rfl,fun p => ⟨reaches p,returns p,different p⟩⟩

#print axioms generation
#print axioms unchanged
#print axioms other
#print axioms two_minimal
end AbsoluteShtuka.Realization.Carriers
