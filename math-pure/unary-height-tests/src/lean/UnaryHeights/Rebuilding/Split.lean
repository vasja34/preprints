module

public import UnaryHeights.Rebuilding.Trace

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

open MatrixDegreeCalculus

theorem regular (a : Matrix k i ℤ) :
    ∃ (s : Matrix i k ℤ) (n : ℤ), n ≠ 0 ∧ a * s * a = n • a := by
  obtain ⟨t,h⟩ := mul_eq_t_sub_eq_top (intMatrixCast ℚ a)
  obtain ⟨n,s,nz,e⟩ := finite_place_eq_algebra_map t
  refine ⟨s,n,nz,injective_matrix_ker_congr ?_⟩
  rw [cast_identity_red_bound,cast_identity_red_bound,e,Matrix.mul_smul,Matrix.smul_mul,h,matrix_identity_matrix]

theorem den (a : Matrix k i ℤ) :
    ∃ (s : Matrix i k ℤ) (n : ℤ), n ≠ 0 ∧
      ∀ x, b.op a (b.op s (b.op a x)) = n • b.op a x := by
  obtain ⟨s,n,h,e⟩ := regular a
  refine ⟨s,n,h,fun x => ?_⟩
  have eq := congrArg (fun M : Matrix k i ℤ => b.op M x) e
  simpa only [op,arithmetic_action_identity,act_identity] using eq

omit [Fintype i] in
theorem cancel (n : ℤ) (nz : n ≠ 0) {x y : i → b.V} (e : n • x = n • y) : x = y :=
  (b.scalar n nz).1 e

theorem free_kernel (a : Matrix k i ℤ) :
    ∃ u : Matrix i i ℤ, (b.op a).ker = (b.op u).range := by
  classical
  obtain ⟨s,n,nz,e⟩ := b.den a
  refine ⟨n • 1 - s * a, ?_⟩
  have formula (v : i → b.V) :
      b.op (n • 1 - s * a) v = n • v - b.op s (b.op a v) := by
    simp only [op,arithmetic_action_identity_matrix_action_and_direct_sum_submodule,act_identity,arithmetic_action_eq_eval,arithmetic_action_identity]
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := (b.scalar n nz).2 x
    have hv : b.op a v = 0 := b.cancel n nz (by rw [← map_zsmul,h,smul_zero])
    exact ⟨v,by rw [formula,hv,map_zero,sub_zero]⟩
  · rintro ⟨v,rfl⟩
    rw [formula,map_sub,map_zsmul,e,sub_self]

theorem free_range (a : Matrix k i ℤ) :
    ∃ u : Matrix k k ℤ, (b.op a).range = (b.op u).ker := by
  classical
  obtain ⟨s,n,nz,e⟩ := b.den a
  refine ⟨n • 1 - a * s, ?_⟩
  ext x
  simp only [LinearMap.mem_range,LinearMap.mem_ker,op,arithmetic_action_identity_matrix_action_and_direct_sum_submodule,act_identity,arithmetic_action_eq_eval,arithmetic_action_identity,sub_eq_zero]
  constructor
  · rintro ⟨v,rfl⟩
    exact (e v).symm
  · intro h
    obtain ⟨v,hv⟩ := (b.scalar n nz).2 (b.op s x)
    refine ⟨v,b.cancel n nz ?_⟩
    change n • v = b.op s x at hv
    rw [← map_zsmul,hv]
    exact h.symm

end Base

end CoveredGeometry
