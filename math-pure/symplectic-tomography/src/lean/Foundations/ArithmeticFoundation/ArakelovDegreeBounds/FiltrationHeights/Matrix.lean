-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem arithmetic_action_identity_filtration_heights {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = arithmeticAction W t fun i => x (i, j) := by
  funext k
  simp [arithmetic_action_eq_sum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem sub_identity_matrix {M : SubmoduleSystem.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.pi A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.pi fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact submodule_system_iff.2 fun j => ⟨_, submodule_system_iff.1 hx j, (arithmetic_action_identity_filtration_heights t x j).symm⟩
  · choose x hx e using fun j => spec_iff_top.1 (submodule_system_iff.1 hy j)
    exact ⟨fun p => x p.2 p.1, submodule_system_iff.2 hx, funext fun p =>
      (congrFun (arithmetic_action_identity_filtration_heights t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem sub_bound_matrix {M : SubmoduleSystem.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.pi fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.pi fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine submodule_system_iff.2 fun j' => ?_
  have e : (fun i => arithmeticAction M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [arithmetic_action_eq_sum, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (submodule_system_iff.1 hx j)

theorem map_pi_submodules {M : SubmoduleSystem.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.pi fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.pi fun _ : J' => A := by
  refine le_antisymm (sub_bound_matrix P A) ?_
  rw [← Sub.matrix_eq_s (Sub.pi fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← h_identity]
  exact mono_identity _ (sub_bound_matrix Q A)

omit [Fintype κ] [Fintype J] in
theorem sel_eq_submatrix (f : κ → ι) (t : Matrix ι J R) : selImpl R f * t = t.submatrix f id := matrix_eq_submatrix f t

omit [Fintype ι] [Fintype J] in
theorem sel_eq_submatrix_matrix (t : Matrix J κ R) (e : κ ≃ ι) : t * selImpl R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [selImpl]
  · simp [selImpl, ← e.symm_apply_eq, h.symm]

theorem rank_map_of_left_inverse {M : FiniteMassSubmoduleSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : rank (A.map t : M.Sub κ) = rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A, comap_submodule_eq_bot h, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem sel_identity_matrix {M : FiniteMassSubmoduleSystem.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : rank (A.map (selImpl R e) : M.Sub κ) = rank A := by
  classical
  refine rank_map_of_left_inverse (s := selImpl R e.symm) ?_ A
  rw [sel_identity, e.self_comp_symm, one_identity_matrix_action_and_direct_sum]
end Blocks

section CoeffEvalCondition
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def restrictScalarsMatrix (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem matrix_eq_repr (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    restrictScalarsMatrix b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem matrix_identity_filtration_heights (b : Module.Basis n K F) (t : Matrix κ ι K) :
    restrictScalarsMatrix b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [restrictScalarsMatrix, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : FiniteMassSubmoduleSystem.{u} K}

theorem matrix_identity_module [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    restrictScalarsMatrix c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * restrictScalarsMatrix c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [restrictScalarsMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem sub_product_submodules_matrix (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    rank (M := M) ((Sub.pi fun _ : m => A).map (restrictScalarsMatrix c t)) = rank (M := M) ((Sub.pi fun _ : m' => A).map (restrictScalarsMatrix c' t)) := by
  classical
  rw [matrix_identity_module c c', ← h_identity, ← h_identity, map_pi_submodules (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine rank_map_of_left_inverse (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem sub_product_submodules [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    rank (M := M) ((Sub.pi fun _ : n × m => A).map (restrictScalarsMatrix (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * rank (M := M) ((Sub.pi fun _ : n => A).map (restrictScalarsMatrix b t)) := by
  have hA : (Sub.pi fun _ : n × m => A).map (selImpl K (Equiv.prodAssoc ι n m)) =
      Sub.pi fun _ : m => Sub.pi fun _ : n => A := by
    refine Sub.ext fun y => sel_iff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact submodule_system_iff.2 fun j => submodule_system_iff.2 fun l => submodule_system_iff.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, submodule_system_iff.2 fun p => submodule_system_iff.1 (submodule_system_iff.1 hy p.2) p.1, rfl⟩
  have ht : selImpl K (Equiv.prodAssoc κ n m) * restrictScalarsMatrix (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => restrictScalarsMatrix b t) * selImpl K (Equiv.prodAssoc ι n m) := by
    rw [sel_eq_submatrix, sel_eq_submatrix_matrix]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [restrictScalarsMatrix, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← sel_identity_matrix (Equiv.prodAssoc κ n m), h_identity, ht, ← h_identity, hA, sub_identity_matrix, submodule_system_eq_sum]
  simp

theorem card_in_proof_matrix (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * rank (M := M) ((Sub.pi fun _ : m => A).map (restrictScalarsMatrix c (t.map φ))) =
      Fintype.card m * rank (M := M) ((Sub.pi fun _ : n => A).map (restrictScalarsMatrix b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [sub_product_submodules_matrix c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (sub_product_submodules b d t A)

theorem sub_identity_filtration_heights (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.pi fun _ : n => Sub.pi U).map (restrictScalarsMatrix b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.columnImage (fun r => restrictScalarsMatrix b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.pi fun p : ι × n => U p.1).map (selImpl K (Equiv.prodAssoc Unit ι n)) =
      Sub.pi fun _ : n => Sub.pi U := by
    refine Sub.ext fun y => sel_iff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact submodule_system_iff.2 fun l => submodule_system_iff.2 fun i => submodule_system_iff.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, submodule_system_iff.2 fun p => submodule_system_iff.1 (submodule_system_iff.1 hy p.2) p.1, rfl⟩
  rw [submodule_system_identity_length, ← hU, h_identity, sel_eq_submatrix_matrix]
  rfl
end CoeffEvalCondition

end ArithmeticProofFramework.BasisTensorProductTheory
