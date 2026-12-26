module

public import SmithLayers.Ordinary

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E]

omit [Fintype E] in
theorem transform_rows (M : Matrix E D ℤ) (v : (D → ℤ) ≃ₗ[ℤ] (D → ℤ)) :
    rowModule (M * (LinearMap.toMatrix' v.toLinearMap).transpose) =
      (rowModule M).map v.toLinearMap := by
  have e (i : E) : (M * (LinearMap.toMatrix' v.toLinearMap).transpose) i = v (M i) := by
    change Matrix.vecMul (M i) (LinearMap.toMatrix' v.toLinearMap).transpose = _
    rw [Matrix.vecMul_transpose,LinearMap.toMatrix'_mulVec]
    rfl
  rw [rowModule, rowModule, Submodule.map_span, ← Set.range_comp]
  simp only [e,Function.comp_def,LinearEquiv.coe_toLinearMap]

theorem span_presentation (M : Matrix E D ℤ) (q : D → ℤ)
    (v : (D → ℤ) ≃ₗ[ℤ] (D → ℤ)) (e : (rowModule M).map v.toLinearMap =
      rowModule (Matrix.diagonal q)) : Reform M (Matrix.diagonal q) := by
  let V := (LinearMap.toMatrix' v.toLinearMap).transpose
  let W := (LinearMap.toMatrix' v.symm.toLinearMap).transpose
  have u : rowModule (M * V) = rowModule (Matrix.diagonal q) := (transform_rows M v).trans e
  obtain ⟨X,x⟩ := write_rows (M := Matrix.diagonal q) (N := M * V)
    fun i => by rw [u]; exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨Y,y⟩ := write_rows (M := M * V) (N := Matrix.diagonal q)
    fun i => by rw [← u]; exact Submodule.subset_span ⟨i,rfl⟩
  refine ⟨V,W,X,Y,?_,?_,x,y⟩
  · rw [show V * W = _ from (Matrix.transpose_mul _ _).symm, (pair_matrices v).2,
      Matrix.transpose_one]
  · rw [show W * V = _ from (Matrix.transpose_mul _ _).symm, (pair_matrices v).1,
      Matrix.transpose_one]

/-- The PID basis theorem supplies independent axes. It does not impose
a divisibility order. That additional condition is checked separately. -/
theorem diagonal_exists (M : Matrix E D ℤ) : ∃ q : D → ℤ, Reform M (Matrix.diagonal q) := by
  let N := rowModule M
  obtain ⟨n,b⟩ := N.smithNormalForm (Pi.basisFun ℤ D)
  let q : D → ℤ := Function.extend b.f b.a (fun _ => 0)
  let v := b.bM.equivFun
  have e (i : Fin n) : v (b.bN i).val = Matrix.diagonal q (b.f i) := by
    rw [b.snf, map_smul]
    funext j
    simp only [v, Pi.smul_apply, Module.Basis.equivFun_self, Matrix.diagonal_apply, q,
      b.f.injective.extend_apply, smul_eq_mul]
    split <;> simp
  refine ⟨q,span_presentation M q v (le_antisymm ?_ ?_)⟩
  · rintro _ ⟨x,hx,rfl⟩
    let y : N := ⟨x,hx⟩
    have a := congrArg (fun z : N => v z.val) (b.bN.sum_repr y)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, e] at a
    change v y.val ∈ _
    rw [← a]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.f i,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨d,rfl⟩
  by_cases h : ∃ i, b.f i = d
  · obtain ⟨i,rfl⟩ := h
    exact ⟨_,(b.bN i).property,e i⟩
  have z : q d = 0 := Function.extend_apply' _ _ _ h
  have s : Matrix.diagonal q d = 0 := by
    funext i
    simp [Matrix.diagonal_apply,z]
  change Matrix.diagonal q d ∈ (rowModule M).map v.toLinearMap
  rw [s]
  exact Submodule.zero_mem _

end SmithLayers.Integral
