-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

def arithmeticAction {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def directSum {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem arithmetic_action_eq_sum [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl
theorem arithmetic_action_identity_measured_systems [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    arithmeticAction W (s * t) = arithmeticAction W s ∘ₗ arithmeticAction W t := by
  ext1 x; funext m
  simp only [arithmetic_action_eq_sum, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem arithmetic_action_identity_comm [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W s (arithmeticAction W t x) = arithmeticAction W (s * t) x := by rw [arithmetic_action_identity_measured_systems]; rfl
@[simp] theorem arithmetic_action_eq_linear_map [Fintype ι] [DecidableEq ι] : arithmeticAction W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmetic_action_eq_sum, Matrix.one_apply]
@[simp] theorem arithmetic_action_eq_zero_matrix_action_and_direct_sum [Fintype ι] : arithmeticAction W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmetic_action_eq_sum]
theorem arithmetic_action_identity_matrix_action_and_direct_sum_measured_systems [Fintype ι] (s t : Matrix κ ι R) : arithmeticAction W (s + t) = arithmeticAction W s + arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmetic_action_eq_sum, add_smul, Finset.sum_add_distrib]
theorem arithmetic_action_identity_matrix_action_and_direct_sum_matrix [Fintype ι] (t : Matrix κ ι R) : arithmeticAction W (-t) = -arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmetic_action_eq_sum]
theorem arithmetic_action_identity_matrix_action_and_direct_sum [Fintype ι] (s t : Matrix κ ι R) : arithmeticAction W (s - t) = arithmeticAction W s - arithmeticAction W t := by
  rw [sub_eq_add_neg, arithmetic_action_identity_matrix_action_and_direct_sum_measured_systems, arithmetic_action_identity_matrix_action_and_direct_sum_matrix, sub_eq_add_neg]
theorem arithmetic_action_identity_matrix [Fintype ι] (c : R) (t : Matrix κ ι R) : arithmeticAction W (c • t) = c • arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmetic_action_eq_sum, Finset.smul_sum, mul_smul]
theorem arithmetic_action_eq_zero [Fintype ι] (x : ι → W) : arithmeticAction W (0 : Matrix κ ι R) x = 0 := by rw [arithmetic_action_eq_zero_matrix_action_and_direct_sum]; rfl
theorem arithmetic_action_identity_submodule_system [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s + t) x = arithmeticAction W s x + arithmeticAction W t x := by
  rw [arithmetic_action_identity_matrix_action_and_direct_sum_measured_systems]; rfl
theorem arithmetic_action_neg [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (-t) x = -arithmeticAction W t x := by rw [arithmetic_action_identity_matrix_action_and_direct_sum_matrix]; rfl
theorem arithmetic_action_identity_matrix_action_and_direct_sum_submodule [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s - t) x = arithmeticAction W s x - arithmeticAction W t x := by
  rw [arithmetic_action_identity_matrix_action_and_direct_sum]; rfl
theorem act_identity [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (c • t) x = c • arithmeticAction W t x := by
  rw [arithmetic_action_identity_matrix]; rfl
theorem arithmetic_action_eq_eval [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction W (1 : Matrix ι ι R) x = x := by rw [arithmetic_action_eq_linear_map]; rfl
theorem arithmetic_action_identity [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := (arithmetic_action_identity_comm s t x).symm
theorem arithmetic_action_eq_elim [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    arithmeticAction W (Matrix.fromRows s t) x = Sum.elim (arithmeticAction W s x) (arithmeticAction W t x) := by
  funext k; cases k <;> simp [arithmetic_action_eq_sum]
theorem arithmetic_action_from_cols [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction W (Matrix.fromCols s t) x = arithmeticAction W s (fun i => x (.inl i)) + arithmeticAction W t fun k => x (.inr k) := by
  funext k; simp [arithmetic_action_eq_sum, Fintype.sum_sum_type]
theorem arithmetic_action_eq_elim_matrix_action_and_direct_sum [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : arithmeticAction W (Matrix.fromBlocks a b c d) x =
      Sum.elim (arithmeticAction W a (fun i => x (.inl i)) + arithmeticAction W b fun k => x (.inr k))
        (arithmeticAction W c (fun i => x (.inl i)) + arithmeticAction W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [arithmetic_action_eq_sum, Fintype.sum_sum_type]
theorem arithmetic_action_identity_function [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    arithmeticAction W (t.submatrix f e) x = arithmeticAction W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [arithmetic_action_eq_sum, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def selImpl (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem arithmetic_action_eq_linear_map_matrix_action_and_direct_sum [Fintype ι] (f : κ → ι) : arithmeticAction W (selImpl R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [arithmetic_action_eq_sum, Finset.sum_eq_single (f k) (fun i _ h => by simp [selImpl, h]) (by simp)]
  simp [selImpl, LinearMap.funLeft_apply]
theorem arithmetic_action_identity_set_like [Fintype ι] (f : κ → ι) (x : ι → W) : arithmeticAction W (selImpl R f) x = x ∘ f := by
  rw [arithmetic_action_eq_linear_map_matrix_action_and_direct_sum]; rfl
theorem sel_identity [Fintype κ] (g : μ → κ) (f : κ → ι) : selImpl R g * selImpl R f = selImpl R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [selImpl, h]) (by simp)]
  simp [selImpl]
theorem one_identity_matrix_action_and_direct_sum [DecidableEq ι] : selImpl R (id : ι → ι) = 1 := by
  ext i j; simp [selImpl, Matrix.one_apply, eq_comm]
theorem mul_vec_lin_in_proof_matrix_action_and_direct_sum {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (selImpl R f).map φ = selImpl S f := by
  ext k i; simp [selImpl, apply_ite φ]
theorem direct_sum_submodules_iff_inl_matrix_action_and_direct_sum {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ directSum A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end ArithmeticProofFramework
