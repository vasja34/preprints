module

public import AbsoluteShtuka
public import AbsoluteShtuka.Realization.Product

@[expose] public section


/-! Scalar multiplication in every finite arity. Both sides of A6
are computed in the extended codomain, including at zero mass. -/
noncomputable section
namespace AbsoluteShtuka.ScalarComparison
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Ranks
open scoped ENNReal

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {I : Type} [Fintype I] [DecidableEq I]
  (q : ℤ) (S : A.M.Sub I)

theorem local_cost (hq : q ≠ 0) :
    let u := q • (1 : Matrix I I ℤ)
    (A.pl p).T.rel (A.realize p (S.map (intMatrixCast ℚ u))) ((A.realize p S).map u) =
      ENNReal.ofReal ((padicValInt p.val q : ℝ) * rank (M := A.M) S) := by
  dsimp only
  obtain ⟨pure,rk⟩ := A.isPure_and_localRank_eq_rank p S
  rw [rational_image A q S hq, A.map_smul_eq_scale_padicValInt p _ pure.1 q hq,
    pure.rel_eq_enn_real (Nat.cast_nonneg _), rk]

theorem special_cost (hq : q ≠ 0) :
    let u := q • (1 : Matrix I I ℤ)
    (A.res p).M.rel (A.red p (S.map (intMatrixCast ℚ u)))
      ((A.red p S).map (intMatrixCast (AlgebraicClosureZMod p) u)) =
      if (p.val : ℤ) ∣ q then ENNReal.ofReal (rank (M := A.M) S) else 0 := by
  dsimp only
  rw [rational_image A q S hq, scalar_cast]
  split_ifs with d
  · rw [(CharP.intCast_eq_zero_iff (AlgebraicClosureZMod p) p.val q).mpr d, zero_smul,
      Sub.matrix_eq_bot, ← A.rank_red p S, rank, ENNReal.ofReal_toReal (rel_distinct _ _)]
  · rw [Sub.smul_mem_map_smul_eq (show (q : AlgebraicClosureZMod p) ≠ 0 from mt
        (CharP.intCast_eq_zero_iff (AlgebraicClosureZMod p) p.val q).mp d).isUnit, Sub.matrix_eq_s]
    exact (A.res p).M.rel_eq_zero_of_le le_rfl

theorem prime_power (n : ℕ) :
    let u := ((p.val : ℤ) ^ n) • (1 : Matrix Unit Unit ℤ)
    let U := step A 0
    let B := U.map (intMatrixCast ℚ u)
    (A.res p).M.rel (A.red p B) ((A.red p U).map (intMatrixCast (AlgebraicClosureZMod p) u)) =
        (if n = 0 then 0 else ENNReal.ofReal (1/2 : ℝ)) ∧
      (A.pl p).T.rel (A.realize p B) ((A.realize p U).map u) =
        ENNReal.ofReal ((n : ℝ) / 2) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have nz : (p.val : ℤ) ^ n ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr p.2.ne_zero)
  have val : padicValInt p.val ((p.val : ℤ) ^ n) = n := by
    rw [← Nat.cast_pow, padicValInt.of_nat, Nat.multiplicity_prime_pow]
  dsimp only
  rw [special_cost A p _ _ nz, local_cost A p _ _ nz, val, half, mul_one_div]
  refine ⟨?_,rfl⟩
  by_cases h : n = 0
  · subst n
    have nd : ¬ (p.val : ℤ) ∣ (1 : ℤ) := by
      rw [← Nat.cast_one (R := ℤ), Int.natCast_dvd_natCast]
      exact fun h => p.2.ne_one (Nat.eq_one_of_dvd_one h)
    simp [nd]
  · simp [h, dvd_pow_self (p.val : ℤ) h]

#print axioms local_cost
#print axioms special_cost
#print axioms prime_power
end AbsoluteShtuka.ScalarComparison
