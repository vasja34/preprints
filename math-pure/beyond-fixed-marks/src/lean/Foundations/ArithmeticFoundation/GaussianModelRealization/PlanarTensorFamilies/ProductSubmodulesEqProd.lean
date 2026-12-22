-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ExponentialColumnBounds
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Pattern

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem mul_eq_inl_product_submodules_eq_prod (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (t' : MvPolynomialMatrix B') (u' : MvPolynomialMatrix A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (integral_identity_identity_evaluation_of_tags s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem inl_identity_planar_tensor_families (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (t' : MvPolynomialMatrix B') (u' : MvPolynomialMatrix A') (K) (z) :
    (integral_identity_identity_evaluation_of_tags s (t.mul t') (u.mul u') K).supportLeUniv z =
      (t.supportLeUniv (fun l => z (.inl (.inl l))) + u.supportLeUniv fun l => z (.inr (.inl l))) +
        (t'.supportLeUniv (fun l => z (.inl (.inr l))) + u'.supportLeUniv fun l => z (.inr (.inr l))) :=
  (inl_identity_mv_polynomial_matrix_shift ..).trans ((congrArg₂ (· + ·) (MvPolynomialMatrix.inl_identity_mv_polynomial_matrix_loc ..) (MvPolynomialMatrix.inl_identity_mv_polynomial_matrix_loc ..)).trans (add_add_add_comm ..))

private theorem inl_identity_product_submodules_eq_prod (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (t' : MvPolynomialMatrix B') (u' : MvPolynomialMatrix A') (k k') (z) :
    ((integral_identity_identity_evaluation_of_tags s t u k).mul (integral_identity_identity_evaluation_of_tags s t' u' k')).supportLeUniv z =
      (t.supportLeUniv (fun l => z (.inl (.inl l))) + u.supportLeUniv fun l => z (.inl (.inr l))) +
        (t'.supportLeUniv (fun l => z (.inr (.inl l))) + u'.supportLeUniv fun l => z (.inr (.inr l))) :=
  (IteNeRightIffFlatTheory.inl_identity_mv_polynomial_matrix_loc ..).trans (congrArg₂ (· + ·) (inl_identity_mv_polynomial_matrix_shift ..) (inl_identity_mv_polynomial_matrix_shift ..))

theorem mul_identity_product_submodules_eq_prod (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (t' : MvPolynomialMatrix B') (u' : MvPolynomialMatrix A') (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (integral_identity_identity_evaluation_of_tags s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (integral_identity_identity_evaluation_of_tags s t u k).ex F G * (integral_identity_identity_evaluation_of_tags s t' u' k').ex F G := by
  rw [← KroneckerMapTraceEnd.mul_identity_exp_mul_refl_trans_gen]
  refine KroneckerMapTraceEnd.not_not_ite_true_eq F G ?_ ?_
  · refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact mul_eq_inl_product_submodules_eq_prod s t u t' u' k k' z
    · rw [inl_identity_planar_tensor_families, inl_identity_product_submodules_eq_prod]
      rfl
  · refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((mul_eq_inl_product_submodules_eq_prod ..).trans rfl)
    · rw [inl_identity_planar_tensor_families, inl_identity_product_submodules_eq_prod]
      rfl

theorem exp_identity_product_submodules_eq_prod [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem value_eq_zero_product_submodules_eq_prod [IsEmpty A] (t u : MvPolynomialMatrix A) : (evalEqZero s t u).ex F G = 0 :=
  KroneckerMapTraceEnd.value_eq_zero_mv_polynomial_matrix_shift F G (funext fun _ => Fintype.sum_empty _)

theorem with_lp_identity (t u : MvPolynomialMatrix A) :
    evalEqZero s t u = (integral_identity_identity_evaluation_of_tags s t u fun β α => aevalIdentitySubmonoid (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem adjoin_identity_eq_aeval_identity {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A) (m : Matrix κ ι ℚ) :
    adjoinIdentity s b a m = (integral_identity_identity_evaluation_of_tags s (MvPolynomialMatrix.detEqFromCols b) (MvPolynomialMatrix.detEqFromCols a) fun β α => aevalIdentitySubmonoid (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (integral_identity_identity_evaluation_of_tags s (MvPolynomialMatrix.detEqFromCols b) (MvPolynomialMatrix.detEqFromCols a) k).up _) (funext₂ fun _ _ => aeval_identity_identity_trans _)

theorem mul_identity_planar_tensor_families (t u : MvPolynomialMatrix A) (t' u' : MvPolynomialMatrix B) :
    (evalEqZero s (t.mul t') (u.mul u')).ex F G = (evalEqZero s t u).ex F G * (evalEqZero s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [value_eq_zero_product_submodules_eq_prod, value_eq_zero_product_submodules_eq_prod, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [value_eq_zero_product_submodules_eq_prod, value_eq_zero_product_submodules_eq_prod F s G t', mul_zero]
  simp only [with_lp_identity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, exp_identity_product_submodules_eq_prod, Prod.ext_iff, aeval_identity_identity_planar_tensor_families]
  rw [mul_identity_product_submodules_eq_prod F s G t u t' u' (fun β α => aevalIdentitySubmonoid (β = α)) fun β α => aevalIdentitySubmonoid (β = α), mul_mul_mul_comm]

theorem product_submodules_eq_prod_planar_tensor_families (Y : P → KroneckerMapTraceEnd) : (IteNeRightIffFlatTheory.productSubmodules Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [KroneckerMapTraceEnd.exp_identity_exp_mul_refl_trans_gen F G (IteNeRightIffFlatTheory.product_submodules_ne_zero h), KroneckerMapTraceEnd.exp_identity_exp_mul_refl_trans_gen F G (h _), IteNeRightIffFlatTheory.product_submodules_eq_sum_product_submodules F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (KroneckerMapTraceEnd.value_eq_zero_mv_polynomial_matrix_shift F G (not_not.1 hp))]
    exact KroneckerMapTraceEnd.value_eq_zero_mv_polynomial_matrix_shift F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, MvPolynomialMatrix (ℬ p)) (u : ∀ p, MvPolynomialMatrix (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem product_submodules_eq_inl (z) : (integral_identity_identity_evaluation_of_tags s (MvPolynomialMatrix.productSubmodules t) (MvPolynomialMatrix.productSubmodules u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem product_submodules_eq_inl_planar_tensor_families (K) (z) : (integral_identity_identity_evaluation_of_tags s (MvPolynomialMatrix.productSubmodules t) (MvPolynomialMatrix.productSubmodules u) K).supportLeUniv z =
    ∑ p, ((t p).supportLeUniv (fun l => z (.inl ⟨p, l⟩)) + (u p).supportLeUniv fun l => z (.inr ⟨p, l⟩)) :=
  (inl_identity_mv_polynomial_matrix_shift ..).trans ((congrArg₂ (· + ·) (MvPolynomialMatrix.product_submodules_eq_sum ..) (MvPolynomialMatrix.product_submodules_eq_sum ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem product_submodules_eq_inl_product_submodules_eq_prod (z) : (IteNeRightIffFlatTheory.productSubmodules fun p => integral_identity_identity_evaluation_of_tags s (t p) (u p) (k p)).supportLeUniv z =
    ∑ p, ((t p).supportLeUniv (fun l => z ⟨p, .inl l⟩) + (u p).supportLeUniv fun l => z ⟨p, .inr l⟩) :=
  (IteNeRightIffFlatTheory.product_submodules_eq_sum ..).trans (sum_congr rfl fun _ _ => inl_identity_mv_polynomial_matrix_shift ..)

theorem product_submodules_eq_prod_mv_polynomial_matrix : (integral_identity_identity_evaluation_of_tags s (MvPolynomialMatrix.productSubmodules t) (MvPolynomialMatrix.productSubmodules u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (integral_identity_identity_evaluation_of_tags s (t p) (u p) (k p)).ex F G := by
  rw [← product_submodules_eq_prod_planar_tensor_families]
  refine KroneckerMapTraceEnd.not_not_ite_true_eq F G ?_ ?_
  · refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact product_submodules_eq_inl s t u k z
    · rw [product_submodules_eq_inl_planar_tensor_families, product_submodules_eq_inl_product_submodules_eq_prod]
      rfl
  · refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((product_submodules_eq_inl ..).trans rfl)
    · rw [product_submodules_eq_inl_planar_tensor_families, product_submodules_eq_inl_product_submodules_eq_prod]
      rfl

theorem exp_identity_nonempty (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem product_submodules_eq_prod (t u : ∀ p, MvPolynomialMatrix (𝒜 p)) :
    (evalEqZero s (MvPolynomialMatrix.productSubmodules t) (MvPolynomialMatrix.productSubmodules u)).ex F G = ∏ p, (evalEqZero s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [with_lp_identity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, exp_identity_nonempty s G h, funext_iff, aeval_identity_identity_submonoid, prod_mul_distrib]
    rw [product_submodules_eq_prod_mv_polynomial_matrix F s G t u fun _ β α => aevalIdentitySubmonoid (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [value_eq_zero_product_submodules_eq_prod, prod_eq_zero (mem_univ p) (value_eq_zero_product_submodules_eq_prod ..)]

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
