-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesComapSubmodule

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open MvPolynomialMatrix
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype ι] [Fintype κ]
  [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem comap_submodule_identity_product_submodules_gt (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (integral_identity_identity_evaluation_of_tags s (t.comapSubmodule φ) (u.comapSubmodule ψ) fun β α => k (φ β) (ψ α)) = integral_identity_identity_evaluation_of_tags s t u k :=
  comap_submodule_identity_mv_polynomial_matrix_shift s t u φ ψ fun _ => Fintype.sum_equiv φ _ _ fun _ => Fintype.sum_equiv ψ _ _ fun _ => rfl

section mul
variable (b : κ → MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A) (m : Matrix κ ι ℚ) (b' : κ' → MvPolynomialMatrix B) (a' : ι' → MvPolynomialMatrix B)
  (m' : Matrix κ' ι' ℚ)

private theorem adjoin_identity_eq_exp_product_submodules_gt [Nonempty A] [Nonempty B] : (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (integral_identity_identity_evaluation_of_tags s (comapSubmodulePlanarTensorFamilies b b') (comapSubmodulePlanarTensorFamilies a a')
      fun β α => aevalIdentitySubmonoid (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [adjoin_identity_eq_aeval_identity, adjoin_identity_eq_aeval_identity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, mul_mul_mul_comm, exp_identity_product_submodules_eq_prod, ← mul_identity_product_submodules_eq_prod,
    ← comap_submodule_identity_product_submodules_gt _ _ (Equiv.prodProdProdComm κ κ' A B) (Equiv.prodProdProdComm ι ι' A B)]
  refine congrArg (fun k => _ * (integral_identity_identity_evaluation_of_tags s (comapSubmodulePlanarTensorFamilies b b') (comapSubmodulePlanarTensorFamilies a a') k).ex F G) (funext₂ fun β α => ?_)
  rw [Prod.ext_iff, aeval_identity_identity_planar_tensor_families]
  exact mul_mul_mul_comm ..

theorem adjoin_identity_bound [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G ≤
      (adjoinIdentity s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [adjoin_identity_eq_exp_product_submodules_gt, adjoin_identity_eq_aeval_identity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero]
  exact mul_le_mul_of_nonneg_left ((shift_uncurry (comap_submodule_gt_product_submodules_comap_submodule b b') (comap_submodule_gt_product_submodules_comap_submodule a a') _).eval_distinct.sum_le_card F hG)
    (Real.exp_pos _).le

private theorem exp_bound_product_submodules_gt {C : Type} [Fintype C] (t : MvPolynomialMatrix C) (k : C → (ι × ι') × A × B → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (integral_identity_identity_evaluation_of_tags s t (detEqFromCols fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (integral_identity_identity_evaluation_of_tags s t (comapSubmodulePlanarTensorFamilies a a') k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  refine ((shift_uncurry (Loc.refl_impl t) (loc_gt_product_submodules_comap_submodule a a') k).eval_distinct.sum_le_card F hG).trans
    ((lab_bound_rec_loc F s t _ _ _ (comapSubmodulePlanarTensorFamilies a a').d (q₀ := .inl none) rfl k hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((shift_uncurry (Loc.refl_impl t) (comap_submodule_gt_loc a a') k).eval_distinct.sum_le_card F hG) (Real.exp_pos _).le))
  rintro (l | l)
  exacts [norm_le_r_exp_identity hR ha l, norm_le_r_exp_identity hR ha' l]

theorem adjoin_identity_bound_product_submodules_gt [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (adjoinIdentity s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [adjoin_identity_eq_exp_product_submodules_gt, adjoin_identity_eq_aeval_identity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, mul_assoc, mul_add, add_comm, add_div, Real.exp_add, ← mul_assoc (KroneckerMapTraceEnd.ex ..)]
  refine mul_le_mul_of_nonneg_left ((exp_bound_product_submodules_gt F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [add_zero_fin_cases_gt, add_zero_fin_cases_gt F G s (comapSubmodulePlanarTensorFamilies b b')]
  exact exp_bound_product_submodules_gt F b b' _ _ hR hb hb' hG
end mul

theorem product_submodules_gt_planar_tensor_families {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → MvPolynomialMatrix A)
    (a : ι → MvPolynomialMatrix A) (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ex F G ^ Fintype.card P ≤
      (adjoinIdentity s (fun g : P → κ => MvPolynomialMatrix.productSubmodules fun p => b (g p)) (fun f : P → ι => MvPolynomialMatrix.productSubmodules fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ¬∀ _ : P, Nonempty A
  · obtain ⟨p, hp⟩ := not_forall.1 hA
    have := not_nonempty_iff.1 hp
    rw [KroneckerMapTraceEnd.value_eq_zero_mv_polynomial_matrix_shift F G (funext fun _ => Fintype.sum_empty _), zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
    exact KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..
  rw [← card_univ, ← prod_const, adjoin_identity_eq_aeval_identity, adjoin_identity_eq_aeval_identity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, prod_mul_distrib,
    exp_identity_nonempty s G (not_not.1 hA), ← product_submodules_eq_prod_mv_polynomial_matrix,
    ← comap_submodule_identity_product_submodules_gt _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
      (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    ((shift_uncurry (product_submodules_gt_product_submodules_comap_submodule b) (product_submodules_gt_product_submodules_comap_submodule a) _).eval_distinct.sum_le_card F hG)) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine congrArg (fun k => (integral_identity_identity_evaluation_of_tags s (productSubmodulesComapSubmodule b P) (productSubmodulesComapSubmodule a P) k).ex F G) (funext₂ fun β α => ?_)
  rw [funext_iff, aeval_identity_identity_submonoid]
  exact prod_mul_distrib

theorem product_submodules_gt {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A) :
    (adjoinIdentity s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (adjoinIdentity s (fun _ : Unit => MvPolynomialMatrix.productSubmodules fun _ : P => t) (fun f : P → ι => MvPolynomialMatrix.productSubmodules fun p => a (f p))
        fun _ _ => 1).ex F G := by
  refine (product_submodules_gt_planar_tensor_families F hG _ a _).trans_eq ?_
  rw [← adjoin_identity_identity_exp_identity F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
  exact congrArg (fun m => (adjoinIdentity s _ _ m).ex F G) (Matrix.ext fun _ _ => prod_const_one)

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
