module

public import AbsoluteShtuka.Results.Mass

@[expose] public section


/-! A comparison with genuinely positive loss, using the prime as the scalar.
The two orders of taking an image and reducing a subspace give different answers.
-/
noncomputable section
namespace AbsoluteShtuka.ImageGap

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open scoped ENNReal

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

def matrix : Matrix Unit Unit ℤ := (p.val : ℤ) • (1 : Matrix Unit Unit ℤ)

theorem over_rationals (U : A.M.Sub Unit) :
    U.map (intMatrixCast ℚ (matrix p)) = U := by
  let c := (p.val : ℚ)
  have nz : c ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have eq : intMatrixCast ℚ (matrix p) = c • (1 : Matrix Unit Unit ℚ) := by
    ext i j
    simp only [matrix, intMatrixCast, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Subsingleton.elim i j, ite_true, mul_one]
    simp [c]
  rw [eq]
  refine le_antisymm ((Sub.matrix_le_s c 1 U).trans (Sub.matrix_eq_s U).le) ?_
  have h := Sub.matrix_le_s c⁻¹ (1 : Matrix Unit Unit ℚ) (U.map (c • (1 : Matrix Unit Unit ℚ)))
  rw [Sub.h_identity, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
    inv_mul_cancel₀ nz, one_smul, Sub.matrix_eq_s, Sub.matrix_eq_s] at h
  exact h

theorem over_residue (U : A.M.Sub Unit) :
    (A.red p U).map (intMatrixCast (AlgebraicClosureZMod p) (matrix p)) = ⊥ := by
  have eq : intMatrixCast (AlgebraicClosureZMod p) (matrix p) = (0 : Matrix Unit Unit (AlgebraicClosureZMod p)) := by
    ext i j
    simp only [matrix, intMatrixCast, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Subsingleton.elim i j, ite_true, mul_one]
    simp
  rw [eq, Sub.matrix_eq_bot]

/-- The defect in A6 is exactly the entire measured dimension in either description. -/
theorem full_gap (U : A.M.Sub Unit) :
    ((A.res p).M.rel (A.red p (U.map (intMatrixCast ℚ (matrix p))))
      ((A.red p U).map (intMatrixCast (AlgebraicClosureZMod p) (matrix p)))).toReal =
      rank (M := A.M) U ∧
    ((A.pl p).T.rel (A.realize p (U.map (intMatrixCast ℚ (matrix p))))
      ((A.realize p U).map (matrix p))).toReal = rank (M := A.M) U := by
  rw [over_rationals, over_residue]
  refine ⟨A.rank_red p U, ?_⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨hp, hr⟩ := A.isPure_and_localRank_eq_rank p U
  rw [matrix, A.map_smul_eq_scale_padicValInt p _ hp.1 _ (Int.natCast_ne_zero.mpr p.property.ne_zero),
    padicValInt_self, Nat.cast_one, ← hp.2.2 1 zero_le_one, (A.pl p).T.rel_inf]
  exact hr

theorem half_gap :
    rank (M := (A.res p).M) (A.red p ((step A 0).map (intMatrixCast ℚ (matrix p)))) = 1/2 ∧
    rank (M := (A.res p).M)
      ((A.red p (step A 0)).map (intMatrixCast (AlgebraicClosureZMod p) (matrix p))) = 0 ∧
    ((A.pl p).T.rel (A.realize p ((step A 0).map (intMatrixCast ℚ (matrix p))))
      ((A.realize p (step A 0)).map (matrix p))).toReal = 1/2 :=
  ⟨by rw [over_rationals, A.rank_red, half], by rw [over_residue, FiniteMassSubmoduleSystem.rank_bot],
    (full_gap A p _).2.trans (half A)⟩

/-- No infinite index can masquerade as a positive real via toReal. -/
private theorem exact_half (x : ℝ≥0∞) (hx : x.toReal = 1/2) :
    x = ENNReal.ofReal (1/2 : ℝ) := by
  have finite : x ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hx
    norm_num at hx
  rw [← hx, ENNReal.ofReal_toReal finite]

/-- The A6 estimate is sharp on the half-step, including in the extended codomain. -/
theorem sharp :
    let U := step A 0
    let B := U.map (intMatrixCast ℚ (matrix p))
    (A.res p).M.rel (A.red p B) ((A.red p U).map (intMatrixCast (AlgebraicClosureZMod p) (matrix p))) =
        ENNReal.ofReal (1/2 : ℝ) ∧
      (A.pl p).T.rel (A.realize p B) ((A.realize p U).map (matrix p)) =
        ENNReal.ofReal (1/2 : ℝ) := by
  have h := full_gap A p (step A 0)
  exact ⟨exact_half _ (h.1.trans (half A)), exact_half _ (h.2.trans (half A))⟩

end AbsoluteShtuka.ImageGap
