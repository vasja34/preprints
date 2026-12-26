-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.RecZModLab
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialEqAeval

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory.SubringIsomorphic
variable {H : PostCarrierPostNode} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem elim_inr_data_at (A B C : SubringIsomorphic H K) : (A ⊞ B ⊞ C).MeasureSubgroupEquivCondition (B ⊞ A ⊞ C) :=
  .ite_mul_ite_ne_right_iff (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem Le.iterate {A B C : SubringIsomorphic H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (existsMatrixDiagonal (Fin n) A ⊞ C) (existsMatrixDiagonal (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (MeasureSubgroupEquivCondition.elim_sum_sum_type (A := existsMatrixDiagonal (Fin 0) A) (B := existsMatrixDiagonal (Fin 0) B) (.ite_mul_ite_ne_right_iff (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : Le F h s G (c ^ n * c) (A ⊞ existsMatrixDiagonal (Fin n) A ⊞ C) (B ⊞ existsMatrixDiagonal (Fin n) B ⊞ C) :=
      (((ih.mul_one_in_proof A hn hG).mul_one_in_proof_is_left_sum_bool (elim_inr_data_at _ _ _) hn hG).trans (h₁.mul_one_in_proof _ hc hG) hn).mul_one_in_proof_is_left_sum_bool
        (elim_inr_data_at _ _ _) hn' hG
    rw [pow_succ]
    refine ((ite_congr_propext A _ (finSuccEquiv n).injective).elim_sum_sum_type C).one_mul_zero_le_one ?_ hG
    refine ((elim_inl_mv_polynomial_eq_aeval A).elim_sum_sum_type C).one_mul_zero_le_one ((equiv_sum_assoc _ _ _).one_mul_zero_le_one ?_ hG) hG
    refine Le.mul_one_in_proof_is_left_sum_bool ?_ ((ite_congr_propext B _ (finSuccEquiv n).symm.injective).elim_sum_sum_type C) hn' hG
    exact (step.mul_one_in_proof_is_left_sum_bool (equiv_sum_assoc_isomorphic _ _ _) hn' hG).mul_one_in_proof_is_left_sum_bool ((elim_exacts B).elim_sum_sum_type C) hn' hG

variable [Nonempty K] {Y : SubringIsomorphic H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem s_le_step (k₀ : K) (hY : (submoduleMembershipSumProductFormulas H K).MeasureSubgroupEquivCondition Y) (hg : Y.ex F h h h ≤ (Y.intermediateFieldGt J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (add_bound_transfer R G ^ 2) (submoduleMembershipSumProductFormulas H K ⊞ (Y.intermediateFieldGt J).symDistinct K) ((Y.intermediateFieldGt J ⊞ (mvPolynomialEqAeval H k₀ g).symDistinct K) ⊞ (Y.intermediateFieldGt J).symDistinct K) := by
  have hc : 0 ≤ add_bound_transfer R G ^ 2 := sq_nonneg _
  have h0 : (Y.recZMod h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((exp_le_submodule_membership F hh hh.le).trans (hY.sum_le_card F hh)).trans_eq (ite_eq_left e))
  have hvImpl : Y.ex F h h h ≤ (Y.intermediateFieldGt J ⊞ mvPolynomialEqAeval H k₀ g).ex F h h h :=
    hg.trans (eval_ne_zero_mv_polynomial_eq_aeval F k₀ g hh ▸ add_bound_is_left_sum_bool F (Y.intermediateFieldGt J) (mvPolynomialEqAeval H k₀ g) hh le_rfl)
  have h1 : Le F h s G (add_bound_transfer R G ^ 2) (Y.symDistinct K) ((mvPolynomialEqAeval H k₀ g).symDistinct K ⊞ (Y.intermediateFieldGt J).symDistinct K) :=
    ((add_bound_sym_distinct F h0 hvImpl hG hh hR hd).mul_one_in_proof_is_left_sum_bool (sym_distinct_ite_ne_right_iff_reducible _ _) hc hG).mul_one_in_proof_is_left_sum_bool (swap_le_rfl _ _) hc hG
  have h2 := (valuation_bound_ite_ne_right_iff_reducible Y J hG).trans (h1.elim_sum_sum_type (Y.intermediateFieldGt J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.elim_sum_sum_type _).one_mul_zero_le_one ((h2.mul_one_in_proof_is_left_sum_bool (swap_le_rfl _ _) hc hG).mul_one_in_proof_is_left_sum_bool (equiv_sum_assoc_isomorphic _ _ _) hc hG) hG

theorem data_at (hY : (submoduleMembershipSumProductFormulas H K).MeasureSubgroupEquivCondition Y) (hg : Y.ex F h h h ≤ (Y.intermediateFieldGt J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (add_bound_transfer R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.intermediateFieldGt J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.intermediateFieldGt J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hG0Impl : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.vleft_le_add_is_left_sum_bool hh.le hs hR hd).trans hG
  have key := (s_le_step (s := s) k₀ hY hg hG0Impl hh hR hd).iterate (sq_nonneg _) hG0Impl (n + 1) ((Y.intermediateFieldGt J).symDistinct K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (existsMatrixDiagonal (Fin (n + 1)) (submoduleMembershipSumProductFormulas H K)).ex F h s G := by
    rw [exp_identity_mv_polynomial_eq_aeval F _ hG0Impl hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (exp_le_submodule_membership F hG0Impl (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := sym_distinct_le_exp (K := K) F (Y.intermediateFieldGt J) hG0Impl hs
  have hp := sym_distinct_le_exp (K := K) F (mvPolynomialEqAeval H k₀ g) hG0Impl hs
  rw [eval_ne_zero_mv_polynomial_eq_aeval F k₀ g hG0Impl] at hp
  have hX := (add_bound_hg0_impl F (Y.intermediateFieldGt J) ((mvPolynomialEqAeval H k₀ g).symDistinct K) hG0Impl hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← exp_identity_mv_polynomial_eq_aeval F _ hG0Impl hh.le, hcard] at hC
  refine low.trans ((((inl_le_rfl_isomorphic _ _).sum_le_card F hG0Impl).trans ((inl_le_rfl_isomorphic _ _).sum_le_card F hG0Impl)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (add_bound_hg0_impl F _ _ hG0Impl hV).trans ((add_le_add (add_bound_hg0_impl F _ _ hG0Impl hV) le_rfl).trans ?_)
  linarith

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory.SubringIsomorphic
