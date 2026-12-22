module

public import UnaryHeights.Observations.Pull

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
attribute [local instance 2200] PseudoMetricSpace.toPseudoEMetricSpace
theorem MatchAt.point (p : Nat.Primes) {f : RankComparison.Arrow A B}
    (g : Geometric A B f) (S : A.M.Sub i) :
    MatchAt A B p (A.realize p S) (B.realize p (f.app i S)) := by
  refine ⟨Modify.cl A p S,Modify.cl B p _,fun n => ?_⟩
  have r : Profiles A B := RankComparison.profile (RankComparison.natural g)
  rw [RankComparison.determined g (RankComparison.geometric r)]
  let F : A.M.Sub i → (place A p).Sub i × (place B p).Sub i :=
    fun X => (trunc A p n X,trunc B p n (cmp r i X))
  have c : Continuous F := (lipschitz A p n).continuous.prodMk
    ((lipschitz B p n).continuous.comp (cmp_iso r i).continuous)
  change S ∈ F ⁻¹' closure (Set.range fun x : Word i => (x.run A p,x.run B p))
  refine closure_minimal ?_ (isClosed_closure.preimage c) (RankComparison.dense A i S)
  rintro _ ⟨e,rfl⟩
  change Both A B p (trunc A p n (ev A e)) (trunc B p n (cmp r i (ev A e)))
  rw [cmp_ev]
  exact Both.words A B p (.seed n e)

theorem Equal.rational (e : Equal A B p) : Profiles A B :=
  profiles (p := p) (fun x => (e x).le)

theorem MatchAt.limit (e : Equal A B p) {S : ℕ → (place A p).Sub i}
    (m : ∀ n, ∃ Y, Both A B p (S n) Y)
    (c : ∀ n, S n = (place A p).subInProof n (S (n+1))) :
    ∃ X, (∃ Y, MatchAt A B p X Y) ∧ ∀ n : ℕ, (place A p).subInProof n X = S n := by
  choose R h using m
  have d (n) : R n = (place B p).subInProof n (R (n+1)) := by
    have t := (h (n+1)).tube n
    rw [← c n] at t
    exact (h n).pair.unique e t.pair
  obtain ⟨X,x,l⟩ := (place A p).limit S (fun n => (h n).lat) c
  obtain ⟨Y,y,r⟩ := (place B p).limit R (fun n => (h n).flip.lat) d
  refine ⟨X,⟨Y,x,y,fun n => ?_⟩,l⟩
  unfold subInProof
  rw [l n,r n]
  exact h n

end HeightTest
