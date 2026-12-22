module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry
public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.MatrixZMod
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.DirectSumSubmodules

@[expose] public section

/-! Exact local terms on every scalar presentation, in the arithmetic framework. -/
noncomputable section
namespace RankConstruction
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open scoped ENNReal

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
  (q : ℤ) (S : A.M.Sub ι)

omit [Fintype ι] in
theorem scalar_cast (K : Type) [Field K] :
    intMatrixCast K (q • (1 : Matrix ι ι ℤ)) = (q : K) • (1 : Matrix ι ι K) := by
  ext i j
  by_cases e : i = j <;> simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, e, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, Int.cast_zero]

theorem rational_image (hq : q ≠ 0) :
    S.map (intMatrixCast ℚ (q • (1 : Matrix ι ι ℤ))) = S := by
  rw [scalar_cast, Sub.smul_mem_map_smul_eq (Int.cast_ne_zero.mpr hq).isUnit, Sub.matrix_eq_s]

theorem scalar_local (hq : q ≠ 0) :
    A.localImageDefect p (q • (1 : Matrix ι ι ℤ)) S =
      padicValInt p.val q * FiniteMassSubmoduleSystem.rank (M := A.M) S := by
  obtain ⟨pure,rk⟩ := A.isPure_and_localRank_eq_rank p S
  rw [ArithmeticGaussianGeometry.localImageDefect, rational_image A q S hq, A.map_smul_eq_scale_padicValInt p _ pure.1 q hq,
    pure.rel_eq_enn_real (Nat.cast_nonneg _), rk, ENNReal.toReal_ofReal]
  exact mul_nonneg (Nat.cast_nonneg _) (subspace_rank_nonneg _)

theorem scalar_product (hq : q ≠ 0) :
    A.globalImageDefect (q • (1 : Matrix ι ι ℤ)) S = Real.log |(q : ℝ)| * FiniteMassSubmoduleSystem.rank (M := A.M) S := by
  unfold ArithmeticGaussianGeometry.globalImageDefect
  simp_rw [scalar_local A _ q S hq, ← mul_assoc]
  exact ((has_sum_log_mul_padic_val_int q).mul_right (FiniteMassSubmoduleSystem.rank (M := A.M) S)).tsum_eq

theorem residue_loss :
    FiniteMassSubmoduleSystem.rank (M := A.M) S -
      FiniteMassSubmoduleSystem.rank (M := (A.res p).M) ((A.red p S).map
        (intMatrixCast (AlgebraicClosureZMod p) (q • (1 : Matrix ι ι ℤ)))) =
      if (p.val : ℤ) ∣ q then FiniteMassSubmoduleSystem.rank (M := A.M) S else 0 := by
  rw [scalar_cast]
  split_ifs with d
  · rw [(CharP.intCast_eq_zero_iff (AlgebraicClosureZMod p) p.val q).mpr d, zero_smul,
      Sub.matrix_eq_bot, FiniteMassSubmoduleSystem.rank_bot, sub_zero]
  · rw [Sub.smul_mem_map_smul_eq (show (q : AlgebraicClosureZMod p) ≠ 0 from mt (CharP.intCast_eq_zero_iff (AlgebraicClosureZMod p) p.val q).mp d).isUnit,
      Sub.matrix_eq_s, A.rank_red p, sub_self]

omit [DecidableEq ι] in
theorem complement_local (V : A.M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    let T := (A.pl p).T
    T.rel (T.o.pow ι) (T.subInProof t (A.realize p V)) =
      ENNReal.ofReal (t * (Fintype.card ι - FiniteMassSubmoduleSystem.rank (M := A.M) V)) := by
  let T := (A.pl p).T
  have calc_rel {X : T.Sub ι} (h : T.IsPure X) :
      T.rel X (T.scale t (T.o.pow ι)) = ENNReal.ofReal (t * T.localRank X) := by
    rw [← T.rel_inf, h.2.2 t ht, h.rel_eq_enn_real ht]
  obtain ⟨pure,rk⟩ := A.isPure_and_localRank_eq_rank p V
  have o := ClosedSubmoduleSystem.is_pure_pow_and_rank (T := T) (ι := ι)
  have e := SubalgebraIsFractionRingCondition.rel_scale_add pure.2.1 t
  rw [calc_rel o.1, calc_rel pure, o.2, rk] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg ht (subspace_rank_nonneg _)), e,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

omit [DecidableEq ι] in
theorem complement_product (V : A.M.Sub ι) :
    HasSum (fun l : Nat.Primes => Real.log l *
      ((A.pl l).T.rel ((A.pl l).T.o.pow ι)
        ((A.pl l).T.subInProof (padicValInt l q) (A.realize l V))).toReal)
      (Real.log |(q : ℝ)| * (Fintype.card ι - FiniteMassSubmoduleSystem.rank (M := A.M) V)) := by
  have le : FiniteMassSubmoduleSystem.rank (M := A.M) V ≤ Fintype.card ι := by
    have top := FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass (M := A.M) (ι := ι)
    rw [A.mass, mul_one] at top
    exact (strict_mono_rank.monotone le_top).trans_eq top
  refine HasSum.congr_fun ((has_sum_log_mul_padic_val_int q).mul_right (Fintype.card ι - FiniteMassSubmoduleSystem.rank (M := A.M) V)) ?_
  intro l
  rw [complement_local A l V (Nat.cast_nonneg _), ENNReal.toReal_ofReal
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr le)), mul_assoc]

end RankConstruction
