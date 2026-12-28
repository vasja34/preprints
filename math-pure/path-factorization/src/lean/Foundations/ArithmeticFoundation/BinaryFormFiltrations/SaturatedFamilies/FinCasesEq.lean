-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.Chart
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.Length

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M) (Λ : Frobenius K)

theorem pull_eq_sum_fin_cases_eq (e : ℕ) : rank ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, rank (𝔟.b (lengthInProof Λ.q r e)) := pull_eq_sum_length Λ.q_pos 𝔟.b e

theorem pull_eq_add (e : ℕ) :
    rank ((𝔟.pull Λ).b (e + 1)) - rank ((𝔟.pull Λ).b e) = rank (𝔟.b (e / Λ.q + 1)) - rank (𝔟.b (e / Λ.q)) := by
  rw [pull_eq_sum_fin_cases_eq, pull_eq_sum_fin_cases_eq, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (add_identity_length_saturated_families Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(add_identity_length_saturated_families Λ.q_pos r e).2 hr, sub_self]

theorem pull_identity_fin_cases_eq : (𝔟.pull Λ).rank = 𝔟.rank := by
  simp only [SaturatedFamily.rank, pull_eq_add]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => rank (𝔟.b (m + 1)) - rank (𝔟.b m)

theorem pull_eq_mul_fin_cases_eq (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).rank - rank ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.rank - rank (𝔟.b m)) := by
  rw [pull_identity_fin_cases_eq, pull_eq_sum_fin_cases_eq, Finset.sum_congr rfl fun r _ => by rw [mul_eq_m r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem pull_iff_fin_cases_eq : (𝔟.pull Λ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← pull_eq_mul_fin_cases_eq]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).monotone_gt_mul (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (pull_eq_mul_fin_cases_eq 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem pull_identity_saturated_families : (𝔟.pull Λ).degree = Λ.q * 𝔟.degree := by
  by_cases h : 𝔟.HasFiniteDegree
  · have h' := ((pull_iff_fin_cases_eq 𝔟 Λ).2 h).tendsto_gt_at_top_tag_kronecker_map.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (pull_eq_mul_fin_cases_eq 𝔟 Λ)) (h.tendsto_gt_at_top_tag_kronecker_map.const_mul _)
  · rw [SaturatedFamily.degree, SaturatedFamily.degree, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pull_iff_fin_cases_eq 𝔟 Λ).1 h), mul_zero]

theorem submatrix_eq_pow (p : K × K) (e : ℕ) (r : Fin Λ.q) : (monomialRow p e).submatrix id (comapDistinct e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (lengthInProof Λ.q r e - 1))) • monomialRow (Λ.φ p.1, Λ.φ p.2) (lengthInProof Λ.q r e) := by
  ext _ j
  have h := (add_iff_length r.2).1 (show lengthInProof Λ.q r e - 1 < lengthInProof Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, lengthInProof Λ.q r e - 1 = j + d := ⟨lengthInProof Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, monomialRow, comapDistinct, Matrix.smul_apply, Λ.apply_eq_pow, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem pull_identity_fiber {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).fiber p = 𝔟.fiber (Λ.φ p.1, Λ.φ p.2) := by
  refine a_eq_b_app_sub (iSup_le fun e => ?_) ?_
  · refine (congrArg (SubmoduleSystem.Sub.map _) (pull_eq_approx 𝔟.b e)).trans_le
      (b_bound_app_sub (bijective_gt_comap_distinct Λ.q_pos e) fun r => ?_)
    rw [submatrix_eq_pow]
    exact (matrix_le_s _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (monomialRow (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [SaturatedFamily.tendsto_nhds_unique_eq _ hp, SaturatedFamily.tendsto_nhds_unique_eq _ (value_ne_zero_length Λ hp), pull_identity_fin_cases_eq]

theorem pow_eq_expand_fin_cases_eq (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : rowPolynomial g i ^ Λ.q = expand K Λ.q (rowPolynomial (g.map Λ.φ) i) :=
  pow_eq_expand Λ (g i 0) (g i 1)

theorem trunc_eq_coeff (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * symPowMatrix g (Λ.q * m)).submatrix (comapDistinct n r') (comapDistinct _ r) =
      (rowPolynomial g 0 ^ (r : ℕ) * rowPolynomial g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (lengthInProof Λ.q r' n) (lengthInProof Λ.q r (Λ.q * m)) * symPowMatrix (g.map Λ.φ) (lengthInProof Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [trunc_eq_dist_bound, trunc_eq_dist_bound]
  refine submatrix_eq_coeff (f := fun j => rowPolynomial g 0 ^ (comapDistinct _ r j : ℕ) * rowPolynomial g 1 ^ (Λ.q * m - 1 - comapDistinct _ r j))
    (nat_degree_lt_e g r) (fun j => ?_) n r'
  have hm := mul_eq_m r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : lengthInProof Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [comapDistinct, h₁, h₂, map_mul, _root_.map_pow, ← pow_eq_expand_fin_cases_eq, ← pow_mul, pow_add]
  ring

theorem pull_eq_fam {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).supportMemIdeal g n = GradedFamily.pull Λ.q (𝔟.supportMemIdeal (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine a_eq_b_app_sub (iSup_le fun e => ?_) ?_
  · refine (monotone_gt_trunc (chartImpl _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (SubmoduleSystem.Sub.map _) (comap_submodule_eq_matrix hg _)).trans (SubmoduleSystem.Sub.h_identity _ _ _)).trans_le ?_
    refine pull_bound Λ.q_pos fun r' r => ?_
    rw [trunc_eq_coeff, ← Matrix.inv_eq_left_inv hinv]
    refine (matrix_le_s _ _ _).trans ?_
    rw [← SubmoduleSystem.Sub.h_identity, ← comap_submodule_eq_matrix hg']
    exact le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [pull_eq_sum_length Λ.q_pos, mul_identity_pull_eq_fam _ hg, mul_identity_pull_eq_fam _ hg', pull_identity_fin_cases_eq, ← Finset.sum_mul, ← Nat.cast_sum,
      ico_eq_exp Λ.q_pos, le_refl]

theorem fin_cases_eq_saturated_families (s : OnePoint K) : toZeroMatrix (Λ.up 1 s) = (toZeroMatrix s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [toZeroMatrix, Frobenius.up]

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
