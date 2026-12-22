module

public import UnaryHeights.Minimality.Trace

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem MarkedSystem MarkedSystem.LocalCore
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory ENNReal NNReal
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {i : Type} [Fintype i]


theorem bound (n : ℕ) (S U : A.M.Sub i) : (place A p).rel (trunc A p n S) (trunc A p n U)
    ≤ ENNReal.ofReal n * A.M.rel S U := by
  let T := place A p
  let Z := T.scale n (T.o.pow i)
  have h := T.rel_bound_ideal_mv_power_series (A.realize p S) (A.realize p U ⊔ Z) Z Z
  rw [sup_assoc,sup_idem,T.rel_eq_zero_rel_identity,add_zero] at h
  exact h.trans ((A.specializationData p).rel_le_enn_real_direct_sum_submodules S U (Nat.cast_nonneg n))

attribute [local instance 2200] PseudoMetricSpace.toPseudoEMetricSpace
theorem lipschitz (n : ℕ) : LipschitzWith (n : ℝ≥0) (trunc A p (i:=i) n) := by
  intro S U
  rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,edist_dist]
  refine (add_le_add (bound A p n S U) (bound A p n U S)).trans_eq ?_
  change _ = _ * ENNReal.ofReal (RealValuedLattice.rankDistance S U)
  rw [← mul_add,RealValuedLattice.rank_distance_eq_rel_add_rel,rel_eq_enn_real_lattice_system,rel_eq_enn_real_lattice_system,
      ENNReal.ofReal_add (RealValuedLattice.rel_nonneg _ _) (RealValuedLattice.rel_nonneg _ _)]
  simp

variable {A} {B : ArithmeticGaussianGeometry} {p : Nat.Primes} {f g : MapAt A B p}
theorem from_finite (m : Domain.NoSmaller A p) (a : Respects A B p f) (b : Respects A B p g)
    (h : ∀ j [Fintype j] (e : RankComparison.Form j),
      f.app j (A.realize p (RankComparison.ev A e)) = g.app j (A.realize p (RankComparison.ev A e))) : f = g := by
  apply determined m a b
  intro i _ S
  have mS := (A.isPure_and_localRank_eq_rank p S).1.1
  apply unique_limit (a.maps _ mS) (b.maps _ mS)
  intro n
  rw [← tube a,← tube b]
  have cl : IsClosed ((trunc A p (i:=i) n) ⁻¹' equal f g i) :=
    (eq_closed a b i).preimage (lipschitz A p n).continuous
  apply closure_minimal _ cl (RankComparison.dense A i S)
  rintro _ ⟨e,rfl⟩
  change f.app i (trunc A p n _) = g.app i (trunc A p n _)
  rw [trunc,tube a,tube b,h]

end MinimalSystems
