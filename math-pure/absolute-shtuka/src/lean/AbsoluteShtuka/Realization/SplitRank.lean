module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.Length
public import Mathlib

@[expose] public section


/- Regular representation split simultaneously in every matrix entry.
   There is no base-change assumption on the measured space. -/
noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.BasisTensorProductTheory ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open scoped Kronecker
variable {K F L n ι κ : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
  [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def evaluateBasis (b : Module.Basis n K F) (e : n ≃ (F →ₐ[K] L)) : Matrix n n L :=
  (Algebra.embeddingsMatrixReindex K L b e).transpose

theorem invertible_eval [IsAlgClosed L] [Algebra.IsSeparable K F]
    (b : Module.Basis n K F) (e : n ≃ (F →ₐ[K] L)) :
    IsUnit (evaluateBasis b e).det := by
  have : Module.Finite K F := Module.Finite.of_basis b
  rw [evaluateBasis,Matrix.det_transpose]
  refine IsUnit.mk0 _ fun h => ?_
  have d := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K L b e
  rw [h,zero_pow (by decide : 2 ≠ 0)] at d
  exact Algebra.discr_not_zero_of_basis K b ((map_eq_zero_iff _ (algebraMap K L).injective).mp d)

theorem eigen_row (b : Module.Basis n K F) (g : F →ₐ[K] L) (x : F) (j : n) :
    ∑ i, g (b i) * algebraMap K L (Algebra.leftMulMatrix b x i j) = g x * g (b j) := by
  have h := congrArg g (b.sum_repr (x * b j))
  rw [map_sum,map_mul g] at h
  simp only [Algebra.smul_def,map_mul g,AlgHom.commutes] at h
  simpa only [Algebra.leftMulMatrix_eq_repr_mul,mul_comm] using h

theorem split_blocks [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis n K F) (e : n ≃ (F →ₐ[K] L)) (t : Matrix κ ι F) :
    ((1 : Matrix κ κ L) ⊗ₖ evaluateBasis b e) * (restrictScalarsMatrix b t).map (algebraMap K L) =
      (Matrix.blockDiagonal fun j : n => t.map (e j)) * ((1 : Matrix ι ι L) ⊗ₖ evaluateBasis b e) := by
  ext ⟨k,j⟩ ⟨i,l⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.blockDiagonal_apply,
    restrictScalarsMatrix]
  exact eigen_row b (e j) (t k i) l

theorem map_split (M : SubmoduleSystem.{0} L) (t : n → Matrix κ ι L) (A : n → M.Sub ι) :
    (Sub.pi A).map (Matrix.blockDiagonal t) = Sub.pi fun j => (A j).map (t j) := by
  have h (x : ι × n → M.W) (j : n) :
      (fun k => arithmeticAction M.W (Matrix.blockDiagonal t) x (k,j)) =
        arithmeticAction M.W (t j) fun i => x (i,j) := by
    funext k
    simp [arithmetic_action_eq_sum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.submodule_system_iff.2 fun j => ⟨_, Sub.submodule_system_iff.1 hx j, (h x j).symm⟩
  · choose x hx eq using fun j => Sub.spec_iff_top.1 (Sub.submodule_system_iff.1 hy j)
    exact ⟨fun p => x p.2 p.1, Sub.submodule_system_iff.2 hx, funext fun p =>
      (congrFun (h (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (eq p.2) p.1)⟩

theorem rank_split [IsAlgClosed L] [Algebra.IsSeparable K F]
    (M : FiniteMassSubmoduleSystem.{0} L) (b : Module.Basis n K F) (e : n ≃ (F →ₐ[K] L))
    (t : Matrix κ ι F) (U : M.Sub ι) :
    rank (M:=M) ((Sub.pi fun _ : n => U).map ((restrictScalarsMatrix b t).map (algebraMap K L))) =
      ∑ j, rank (M:=M) (U.map (t.map (e j))) := by
  classical
  have h := invertible_eval b e
  have eq : ((1 : Matrix κ κ L) ⊗ₖ (evaluateBasis b e)⁻¹) *
      ((1 : Matrix κ κ L) ⊗ₖ evaluateBasis b e) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ h, Matrix.one_kronecker_one]
  rw [← rank_map_of_left_inverse (M:=M) eq, Sub.h_identity, split_blocks, ← Sub.h_identity,
    map_pi_submodules (Matrix.mul_nonsing_inv _ h), map_split, submodule_system_eq_sum]

#print axioms invertible_eval
#print axioms split_blocks
#print axioms rank_split
end AbsoluteShtuka.Realization
