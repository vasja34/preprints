module

public import UnaryHeights.Construction.Witness
public import Mathlib.RingTheory.Discriminant
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.LowSub

@[expose] public section

noncomputable section
namespace IntegralRealization
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.BasisTensorProductTheory Matrix
open scoped Kronecker

variable {K F L ι κ J : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
  [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]

theorem blocks {M : SubmoduleSystem.{0} L} (t : J → Matrix κ ι L) (A : M.Sub ι) :
    (Sub.pi fun _ : J => A).map (blockDiagonal t) =
    Sub.pi fun j => A.map (t j) := by
  have slice (x : ι × J → M.W) (j : J) :
      (fun k => arithmeticAction M.W (blockDiagonal t) x (k,j)) =
      arithmeticAction M.W (t j) (fun i => x (i,j)) := by
    funext k
    simp [arithmetic_action_eq_sum,Fintype.sum_prod_type,blockDiagonal_apply]
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x,hx,rfl⟩
    exact submodule_system_iff.2 fun j => ⟨_, submodule_system_iff.1 hx j, (slice x j).symm⟩
  · choose x hx e using fun j => spec_iff_top.1 (submodule_system_iff.1 hy j)
    exact ⟨fun p => x p.2 p.1, submodule_system_iff.2 hx, funext fun p =>
      (congrFun (slice (fun q => x q.2 q.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

variable (b : Module.Basis J K F) (e : J ≃ (F →ₐ[K] L))
def evaluation : Matrix J J L := Matrix.of fun j i => e j (b i)

theorem invertible [FiniteDimensional K F] [Algebra.IsSeparable K F] [IsAlgClosed L] :
    IsUnit (evaluation b e).det := by
  have h : evaluation b e = (Algebra.embeddingsMatrixReindex K L b e)ᵀ := by
    ext
    simp [evaluation, Algebra.embeddingsMatrixReindex]
  rw [h, det_transpose]
  refine isUnit_iff_ne_zero.mpr fun hz => ?_
  have hd := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K L b e
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at hd
  exact ((map_ne_zero (algebraMap K L)).mpr (Algebra.discr_not_zero_of_basis K b)) hd

theorem evaluate_mul (x : F) (j i : J) :
    ∑ l, evaluation b e j l * algebraMap K L (Algebra.leftMulMatrix b x l i) =
    e j x * evaluation b e j i := by
  have h := congrArg (e j) (b.sum_repr (x * b i))
  simpa [evaluation,Algebra.leftMulMatrix_eq_repr_mul,Algebra.smul_def,mul_comm] using h

theorem split [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι F) :
    ((1 : Matrix κ κ L) ⊗ₖ evaluation b e) * ((restrictScalarsMatrix b t).map (algebraMap K L)) =
    blockDiagonal (fun j => t.map (e j)) * ((1 : Matrix ι ι L) ⊗ₖ evaluation b e) := by
  ext ⟨k,j⟩ ⟨i,l⟩
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.blockDiagonal_apply,restrictScalarsMatrix] using evaluate_mul b e (t k i) j l

theorem orbit_sum [FiniteDimensional K F] [Algebra.IsSeparable K F] [IsAlgClosed L]
    {M : FiniteMassSubmoduleSystem.{0} L} (t : Matrix κ ι F) (S : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := M) ((Sub.pi fun _ : J => S).map ((restrictScalarsMatrix b t).map (algebraMap K L))) =
    ∑ j, FiniteMassSubmoduleSystem.rank (M := M) (S.map (t.map (e j))) := by
  classical
  have inv := invertible b e
  have h : ((1 : Matrix κ κ L) ⊗ₖ (evaluation b e)⁻¹) * ((1 : Matrix κ κ L) ⊗ₖ evaluation b e) = 1 := by
    rw [← mul_kronecker_mul, one_mul, nonsing_inv_mul _ inv, one_kronecker_one]
  rw [← rank_map_of_left_inverse h, h_identity, split b e, ← h_identity, map_pi_submodules (mul_nonsing_inv _ inv), blocks, submodule_system_sub_low_sub]

end IntegralRealization
