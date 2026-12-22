-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import Mathlib

@[expose] public section

open Finset Filter Topology Polynomial

namespace ArithmeticProofFramework.ProdIteEqNatDegreeProdLeTheory

def existsIdealMvPolynomial {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem injective_gt_one_point {N : ℕ} : Function.Injective (existsIdealMvPolynomial (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

noncomputable def zeroLocusNeEval {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ existsIdealMvPolynomial j

theorem eval_identity_zero_locus_ne_eval {N : ℕ} (j k : Fin N) : (zeroLocusNeEval j).eval (existsIdealMvPolynomial k) = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self injective_gt_one_point.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

theorem univ_le_card_zero_locus_ne_eval {N : ℕ} (j : Fin N) : (zeroLocusNeEval j).natDegree ≤ N := by
  rw [zeroLocusNeEval, Lagrange.natDegree_basis injective_gt_one_point.injOn (mem_univ _)]
  simp

theorem coeff_identity_zero_locus_ne_eval {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (zeroLocusNeEval ρ).coeff k * p.eval (existsIdealMvPolynomial ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate injective_gt_one_point.injOn hd]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, zeroLocusNeEval]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem coeff_identity_labelled_tensors {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (zeroLocusNeEval ρ).coeff k * existsIdealMvPolynomial ρ ^ m = if k = m then 1 else 0 := by
  have := coeff_identity_zero_locus_ne_eval (X ^ m : ℚ[X]) (by simpa using hm) k
  simpa [coeff_X_pow] using this.symm

theorem a_le_b_zero_locus_ne_eval {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := h n
  nlinarith

theorem a_le_b_hequiv_condition {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ := η / (G * D + 1) with hδ
  have hValueNonneg : 0 < δ := by positivity
  have hGδ : G * D * δ ≤ η := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine a_le_b_zero_locus_ne_eval (c := G * (δ - Real.log δ)) fun n => (h n).trans ?_
  have h1 := Real.log_le_sub_one_of_pos (x := δ * (D * n + 1)) (by positivity)
  rw [Real.log_mul hValueNonneg.ne' (by positivity)] at h1
  have h2 : G * Real.log (D * n + 1) ≤ G * (δ * (D * n + 1) - Real.log δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hG
  have h3 := mul_le_mul_of_nonneg_left hGδ (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

end ArithmeticProofFramework.ProdIteEqNatDegreeProdLeTheory
