-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.KroneckerTrace

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory

variable {C R A B : Type}

theorem a_identity_add_identity (a : Tag C) : a.existsCharZeroIsAlgClosed.existsCharZeroIsAlgClosed = a := by simp [Tag.existsCharZeroIsAlgClosed]

theorem matrix_transpose_transpose_eq (r : CardMonoCondition C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : r.matrixGeneralLinearGroup.matrixGeneralLinearGroup.N b a m = r.N b a m := by
  rw [PreorderMatrixColTagData.tag_identity, PreorderMatrixColTagData.tag_identity, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact a_identity_add_identity _

theorem tag_transpose_add_identity {r : CardMonoCondition C R} {τ t₀ : R} (h : r.TagMatrixConditionTagPreorder τ t₀) : r.matrixGeneralLinearGroup.TagMatrixCondition τ t₀ := by
  intro ι κ _ _ b a m c
  rw [PreorderMatrixColTagData.tag_identity, PreorderMatrixColTagData.tag_identity]
  convert h (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl

theorem tag_eq_add_identity (e : MvPolynomialMatrix A) (c : ℝ) : (e.up c).matrixGeneralLinearGroup = e.matrixGeneralLinearGroup.up c := rfl

theorem eval_iff_identity_mv_polynomial_matrix (e : MvPolynomialMatrix A) (c t : ℝ) : (e.up c).evalIff t = (e.evalIff t).up (t * c) := by
  simp only [MvPolynomialMatrix.up, MvPolynomialMatrix.evalIff, mul_add]
  rfl

theorem eval_iff_identity (e : MvPolynomialMatrix A) (s t : ℝ) : (e.evalIff s).evalIff t = e.evalIff (t * s) := by
  simp only [MvPolynomialMatrix.evalIff, smul_smul, mul_assoc]

theorem eval_iff_identity_add_identity (e : MvPolynomialMatrix A) (f : MvPolynomialMatrix B) (t : ℝ) : (e.mul f).evalIff t = (e.evalIff t).mul (f.evalIff t) := by
  simp only [MvPolynomialMatrix.evalIff, MvPolynomialMatrix.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem add_identity_mv_polynomial_matrix (e : MvPolynomialMatrix A) (f : MvPolynomialMatrix B) (c d : ℝ) : (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [MvPolynomialMatrix.up, MvPolynomialMatrix.mul]
  congr 1
  ring

end ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory
