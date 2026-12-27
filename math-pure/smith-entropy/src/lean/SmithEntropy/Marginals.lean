module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

/-! The determinant bound is witnessed by the one-row marginals of the absolute permutation weights. -/

namespace SmithEntropy


def term (x : ℤ) (t : ℝ) := t * Real.log |(x:ℝ)| + Real.negMulLog t

@[simp] theorem term_zero (x : ℤ) : term x 0 = 0 := by simp [term]

namespace Matching

open Real Equiv
variable {R : Type} [Fintype R] [DecidableEq R]
variable (b : Matrix R R ℤ)

def mass (σ : Perm R) : ℝ := ∏ j, |(b j (σ j) : ℝ)|
def normalizer := ∑ σ, mass b σ
def prob (σ : Perm R) := mass b σ / normalizer b
def marginal (j i : R) := ∑ σ : Perm R, if σ j = i then prob b σ else 0

theorem lower : |(b.det : ℝ)| ≤ normalizer b := by
  rw [← Matrix.det_transpose b,Int.cast_det,Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro σ _
  have s : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;> simp [e]
  rw [abs_mul,s,one_mul,Finset.abs_prod]
  exact le_rfl

theorem positive (h : b.det ≠ 0) : 0 < normalizer b :=
  lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr h)) (lower b)

omit [DecidableEq R] in
theorem mass_nonneg (σ : Perm R) : 0 ≤ mass b σ :=
  Finset.prod_nonneg fun _ _ => abs_nonneg _

theorem prob_nonneg (σ : Perm R) : 0 ≤ prob b σ :=
  div_nonneg (mass_nonneg b σ) ((abs_nonneg _).trans (lower b))

theorem total (h : b.det ≠ 0) : ∑ σ, prob b σ = 1 := by
  simp only [prob,← Finset.sum_div]
  exact div_self (positive b h).ne'

theorem marg_nonneg (j i : R) : 0 ≤ marginal b j i := by
  apply Finset.sum_nonneg
  intro σ _
  split
  · exact prob_nonneg _ _
  · exact le_rfl

theorem supported (j i : R) (h : b j i = 0) : marginal b j i = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  split
  · rename_i e
    have m : mass b σ = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [e,h])
    rw [prob,m,zero_div]
  · rfl

theorem assigned (σ : Perm R) (j : R) : prob b σ ≤ marginal b j (σ j) := by
  unfold marginal
  have k := Finset.single_le_sum (s := Finset.univ)
    (f := fun τ : Perm R => if τ j = σ j then prob b τ else 0)
    (fun τ _ => ite_nonneg (prob_nonneg _ _) le_rfl) (Finset.mem_univ σ)
  simpa using k

theorem row (h : b.det ≠ 0) (j : R) : ∑ i, marginal b j i = 1 := by
  unfold marginal
  rw [Finset.sum_comm]
  simpa using total b h

theorem column (h : b.det ≠ 0) (i : R) : ∑ j, marginal b j i = 1 := by
  unfold marginal
  rw [Finset.sum_comm,← total b h]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [←Equiv.eq_symm_apply]
  simp

theorem product_bound (h : b.det ≠ 0) :
    (∑ σ : Perm R, ∏ j, marginal b j (σ j)) ≤ 1 := by
  let f : (R → R) → ℝ := fun τ => ∏ j, marginal b j (τ j)
  let inc : Perm R → (R → R) := fun σ => σ
  have inj : Function.Injective inc := fun _ _ e => Equiv.ext (congrFun e)
  have s : (∑ τ : R → R, f τ) = 1 := by
    simpa [row b h] using (Fintype.prod_sum (κ := fun _ : R => R) (marginal b)).symm
  rw [← s]
  have e := Finset.sum_le_sum_of_subset_of_nonneg
      (f := f) (Finset.subset_univ (Finset.univ.image inc))
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => marg_nonneg _ _ _)
  rw [Finset.sum_image inj.injOn] at e
  exact e

end Matching
end SmithEntropy
