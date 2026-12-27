import NoisyTomography.Secant

/-! A computable Frobenius bound for tests made at any positive table. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {α : Type} [Fintype α] [DecidableEq α] {A C : Sq α}

theorem dual_factors (ha : A.PosDef) :
    ∃ P U : Sq α, Pᵀ*P = A ∧ Uᵀ*U = A⁻¹ ∧ Pᵀ*U = 1 := by
  obtain ⟨P,_,e⟩ := gram_factor ha
  refine ⟨P,P*A⁻¹,e.symm,?_,?_⟩
  · rw [transpose_mul,symmetric ha.inv,Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ,
      ← e,mul_nonsing_inv _ (det_unit ha),Matrix.mul_one]
  · rw [← Matrix.mul_assoc,← e,mul_nonsing_inv _ (det_unit ha)]

theorem gap_lower (ha : A.PosDef) (hc : C.PosDef) :
    froSq (A-C) ≤ trace A * trace C * gap A C := by
  obtain ⟨P,U,hp,hu,he⟩ := dual_factors ha
  obtain ⟨Q,W,hq,hw,hf⟩ := dual_factors hc
  have hf' : Wᵀ * Q = 1 := by simpa using congrArg Matrix.transpose hf
  let D := A-C
  have hs : Dᵀ = D := by rw [show D = A-C from rfl,transpose_sub,symmetric ha,symmetric hc]
  let T := U*D*Wᵀ
  have eq : gap A C = froSq T := by
    rw [gap_product ha hc]
    change trace (A⁻¹ * D * C⁻¹ * D) = froSq (U*D*Wᵀ)
    rw [froSq, transpose_mul, transpose_mul, hs, transpose_transpose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle]
    rw [← hu,← hw]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ U D, Matrix.mul_assoc _ Uᵀ (U * D), trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have f : Pᵀ*T*Q = D := by
    unfold T
    rw [← Matrix.mul_assoc Pᵀ,← Matrix.mul_assoc Pᵀ,he,one_mul,
      Matrix.mul_assoc D Wᵀ Q,hf',Matrix.mul_one]
  have b := (fro_product (Pᵀ*T) Q).trans
    (mul_le_mul_of_nonneg_right (fro_product Pᵀ T) (fro_nonneg Q))
  rw [f, fro_trans, ← eq, show froSq P = trace A by rw [froSq,hp],
    show froSq Q = trace C by rw [froSq,hq], mul_right_comm] at b
  exact b

omit [DecidableEq α] in
theorem trace_cauchy (D W : Sq α) :
    trace (D * W) ^ 2 ≤ froSq D * froSq W := by
  have h := dot_bound (fun k : α × α => D k.2 k.1) (fun k => W k.1 k.2)
  rw [dotProduct,normSq,normSq,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type] at h
  rw [fro_sum,fro_sum,trace_mul_comm]
  simp only [trace,diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm (f := fun i j => D i j ^ 2)]
  simpa only [mul_comm] using h

theorem strict_support (ha : A.PosDef) (hc : C.PosDef) (hne : A ≠ C) :
    log C.det - log A.det < trace (A⁻¹ * (C-A)) := by
  let D := (1/2:ℝ) • A + (1/2:ℝ) • C
  have hd : D.PosDef := (ha.smul (by norm_num : (0:ℝ) < 1/2)).add (hc.smul (by norm_num))
  have he : A ≠ D := by
    intro e
    apply hne
    have b : 2 • D = A+C := by unfold D; module
    rw [← e,two_smul] at b
    exact add_left_cancel b
  have a := supporting ha hd
  have b := supporting hd hc
  have g := gap_pos ha hd he
  rw [gap,Matrix.sub_mul,trace_sub,show A-D = -(D-A) by abel,Matrix.mul_neg,Matrix.mul_neg,
    trace_neg,trace_neg] at g
  rw [show C-D = D-A by unfold D; module] at b
  rw [show C-A = (D-A)+(D-A) by unfold D; module,Matrix.mul_add,trace_add]
  linarith

end NoisyTomography
