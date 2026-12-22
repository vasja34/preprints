module

public import UnaryHeights.Minimality.Marks

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem MarkedSystem MarkedSystem.LocalCore
open RankComparison
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {f : MapAt A B p}

-- No rational or residue comparison is part of the input.
structure Test (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (f : MapAt A B p) : Prop where
  laws : Respects A B p f
  index : ∀ i [Fintype i] X Y, (place B p).rel (f.app i X) (f.app i Y) = (place A p).rel X Y
  finite : ∀ i [Fintype i] (e : Form i),
    f.app i (A.realize p (ev A e)) = B.realize p (ev B e)

theorem detect (h : Test A B p f) (q : Probe) : RankComparison.read A p q = RankComparison.read B p q := by
  have top : f.app Unit (A.realize p (⊤ : A.M.Sub Unit)) = B.realize p (⊤ : B.M.Sub Unit) := by
    simpa only [full_ev] using h.finite Unit (RankComparison.full Unit)
  unfold RankComparison.read IntegralRealization.localRank
  rw [← h.index Unit,Hom.app_map,h.laws.scale _ _ (A.isPure_and_localRank_eq_rank p _).1.1,top,h.finite]

theorem detects (h : Test A B p f) : Ranking A B p := by
  intro q r
  rw [detect h q,detect h r]
  exact id

section
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory ENNReal
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
attribute [local instance 2200] PseudoMetricSpace.toPseudoEMetricSpace

theorem recover (h : Test A B p f) {r : RankComparison.Arrow A B} (a : Geometric A B r)
    (i : Type) [Fintype i] (S : A.M.Sub i) :
    f.app i (A.realize p S) = B.realize p (r.app i S) := by
  have pr : Profiles A B := RankComparison.rational (ranking_iff.mp (detects h))
  have iso : Continuous (r.app i) := by
    rw [RankComparison.determined a (geometric pr)]
    exact (cmp_iso pr i).continuous
  refine unique_limit (h.laws.maps _ (A.isPure_and_localRank_eq_rank p S).1.1) (B.isPure_and_localRank_eq_rank p _).1.1 fun n => ?_
  rw [← tube h.laws]
  have cont := ((h.laws.continuous i).comp (lipschitz A p (i:=i) n).continuous)
  have e : f.app i ∘ trunc A p n = trunc B p n ∘ r.app i := by
    apply (RankComparison.dense A i).equalizer cont ((lipschitz B p n).continuous.comp iso)
    funext t
    simp only [Function.comp_apply,trunc,tube h.laws,on_terms a.1,h.finite]
  exact congrFun e S
end

end MinimalSystems
