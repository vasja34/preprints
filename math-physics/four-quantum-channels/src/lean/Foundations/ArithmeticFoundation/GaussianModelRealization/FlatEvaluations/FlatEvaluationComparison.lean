-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.Local
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.AddIdentity
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.EqvEvalIff
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.AevalIdentityCondition

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) (L : ℝ)

def inlInrInl : KroneckerMapTraceEnd where
  V := MoveCarrier E
  X _ := MoveCarrierLocal ρ κ I j
  T := tendstoGtElimDistinct s I E j
  y := inlInrLocal E j L
  wt := inlLocal s I E j
  finsuppStrictBound := -(L * submoduleRatFunc I j)

def adjoinIdentityCMFieldProperties (E : κ → Finset ℝ) : KroneckerMapTraceEnd :=
  adjoinIdentity L (fun _ : ρ => MvPolynomialMatrix.sub_polynomial_matrix_congruence (UniformDyadicSample I j)) (fun i => (cMFieldPropertiesPlanarTensorFamilies I j (s.x i) (E i)).up (s.β i)) (s.v.map (↑))

private theorem c_m_field_properties_gt : AevalIdentityConditionFlatEvaluations (inlInrInl s I E j L) (fun p : ρ × κ × UniformDyadicSample I j =>
    inlLab s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := fun z => by
  simp only [inlInrInl, tendstoGtElimDistinct, Fintype.sum_prod_type, aeval_identity_identity_trans]

private theorem inl_lab_eq_mul (r i ω) :
    (inlInrInl s I E j L).supportLeUniv (inlLab s I E j r i ω) = s.β i - ioiLogUniv (s.x i) I j - L * submoduleRatFunc I j := by
  refine congrArg (· + -(L * submoduleRatFunc I j)) (Fintype.sum_eq_single (α := MoveCarrier E) (.inl false) ?_)
  rintro ((_ | _) | e) h
  exacts [absurd rfl h, rfl, rfl]

private def recSupIdentity (p : ρ × κ × UniformDyadicSample I j) : ∀ v, (adjoinIdentityCMFieldProperties s I j L fun _ => E).X v :=
  Sum.rec (MvPolynomialMatrix.supIdentity (fun _ : ρ => MvPolynomialMatrix.sub_polynomial_matrix_congruence (UniformDyadicSample I j)) p.1 fun _ => p.2.2)
    (MvPolynomialMatrix.supIdentity (fun i => (cMFieldPropertiesPlanarTensorFamilies I j (s.x i) E).up (s.β i)) p.2.1 (Option.rec p.2.2 fun e => p.2.2.lab (s.x p.2.1 e)))

variable {s I E j L} in
private theorem inl_identity_flat_evaluation_comparison (r i ω) : recSupIdentity s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω :=
  MvPolynomialMatrix.sup_identity_identity_trans (a := fun _ : ρ => MvPolynomialMatrix.sub_polynomial_matrix_congruence (UniformDyadicSample I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem inr_identity_flat_evaluation_comparison (r i ω) : recSupIdentity s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω :=
  MvPolynomialMatrix.sup_identity_identity_trans (a := fun i => (cMFieldPropertiesPlanarTensorFamilies I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem inr_eq_lab (r i ω) (e : E) :
    recSupIdentity s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.lab (s.x i e)) :=
  MvPolynomialMatrix.sup_identity_identity_trans (a := fun i => (cMFieldPropertiesPlanarTensorFamilies I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem inr_eq_none (r ω) {i c} (h : c ≠ i) (l) :
    recSupIdentity s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none :=
  MvPolynomialMatrix.sup_identity_eq_none (a := fun i => (cMFieldPropertiesPlanarTensorFamilies I j (s.x i) E).up (s.β i)) _ h l

private theorem aeval_identity_identity_flat_evaluation_comparison {A : Type} {e : MvPolynomialMatrix A} {ψ} (h : FlatRecTheory.ImpCongrRightData e ψ) (ω x) : e.T ω x = aevalIdentitySubmonoid (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · rw [aeval_identity_eq_one hx, hx, h.one]
  · rw [aeval_identity_eq_zero_submonoid hx, h.zero ω x hx]

private theorem rec_gt_gt :
    AevalIdentityConditionFlatEvaluations (adjoinIdentityCMFieldProperties s I j L fun _ => E) (recSupIdentity s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) :=
  adjoin_identity_gt_aeval_identity_condition L (fun _ => aeval_identity_identity_flat_evaluation_comparison (FlatRecTheory.ImpCongrRightData.sub_polynomial_matrix_congruence _))
    (fun i => aeval_identity_identity_flat_evaluation_comparison ((FlatRecTheory.rec_gt_eqv_eval_iff I j (s.x i) E).up (s.β i))) _

private theorem mul_identity_flat_evaluation_comparison (p) : (adjoinIdentityCMFieldProperties s I j L fun _ => E).supportLeUniv (recSupIdentity s I E j L p) =
    s.β p.2.1 - ioiLogUniv (s.x p.2.1) I j - L * submoduleRatFunc I j := by
  refine (adjoin_identity_eq_inl ..).trans (congrArg (· - L * submoduleRatFunc I j) ?_)
  refine (congrArg₂ (· + ·) (MvPolynomialMatrix.sup_identity_identity_det_eq_from_cols _) (MvPolynomialMatrix.sup_identity_identity_det_eq_from_cols _)).trans ?_
  simp [MvPolynomialMatrix.supportLeUniv, MvPolynomialMatrix.sub_polynomial_matrix_congruence, MvPolynomialMatrix.up, cMFieldPropertiesPlanarTensorFamilies, sub_eq_neg_add]

private theorem z_x_condition_gt_flat_evaluation_comparison : (adjoinIdentityCMFieldProperties s I j L fun _ => E).ZXCondition (inlInrInl s I E j L) := by
  refine (rec_gt_gt s I E j L).eval_distinct (c_m_field_properties_gt s I E j L) ?_ fun p =>
    ((mul_identity_flat_evaluation_comparison ..).trans (inl_lab_eq_mul ..).symm).le
  rintro v ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  rcases v with l | l
  · have ht := Prod.mk.inj (h (.inl true) (by rcases l with _ | l <;> exact (zero_add _).symm))
    obtain rfl := Sum.inr.inj ht.1
    obtain rfl := UniformDyadicSample.injective_cm_field_properties ht.2
    rfl
  have source (hl : (adjoinIdentityCMFieldProperties s I j L fun _ => E).y (.inr l) = 0) :
      recSupIdentity s I E j L (r, i, ω) (.inr l) = recSupIdentity s I E j L (r', i', ω') (.inr l) := by
    have ho := Prod.mk.inj (h (.inl false) hl.symm)
    obtain rfl := Sum.inl.inj ho.1
    obtain rfl := UniformDyadicSample.injective_cm_field_properties ho.2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact source rfl
  · exact source rfl
  · have he := Prod.mk.inj (h (.inr e) rfl)
    obtain rfl : i = i' := Sum.inl.inj he.1
    by_cases hc : c = i
    · subst hc
      exact (inr_eq_lab ..).trans ((congrArg some he.2).trans (inr_eq_lab ..).symm)
    · exact (inr_eq_none _ _ hc _).trans (inr_eq_none _ _ hc _).symm

private theorem z_x_condition_gt_rec_gt : (inlInrInl s I E j L).ZXCondition ((adjoinIdentityCMFieldProperties s I j L fun _ => E).recGt (M := κ) (.inr none) id
    fun e : E => !₂[e * derivMemW j, 0]) := by
  refine (c_m_field_properties_gt s I E j L).eval_distinct ((rec_gt_gt s I E j L).rec_gt _ _ _) ?_ fun p =>
    ((inl_lab_eq_mul ..).trans ((KroneckerMapTraceEnd.inl_identity_fam_box ..).trans (mul_identity_flat_evaluation_comparison ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain rfl : i = i' := h (.inl (.inr none)) rfl
    obtain rfl : ω = ω' := Option.some.inj
      ((inr_identity_flat_evaluation_comparison ..).symm.trans ((h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (inr_identity_flat_evaluation_comparison ..)))
    rfl
  · obtain rfl : r = r' := h (.inl (.inl none)) (zero_add _)
    obtain rfl : ω = ω' := Option.some.inj
      ((inl_identity_flat_evaluation_comparison ..).symm.trans ((h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (inl_identity_flat_evaluation_comparison ..)))
    rfl
  · obtain rfl : i = i' := h (.inr e) rfl
    exact congrArg (Prod.mk (Sum.inl i)) (Option.some.inj
      ((inr_eq_lab ..).symm.trans ((h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (inr_eq_lab ..))))

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem single_identity_bound_flat_evaluation_comparison (hE : ∀ i, RenamingConditionUniformDyadicSamples (s.x i) E) :
    (adjoinIdentityCMFieldProperties s I j L fun i => singleIdentityUltrafilterRec (s.x i)).ex F L ≤ (inlInrInl s I E j L).ex F L :=
  ((matrix_comap_submodule (fun _ => MvPolynomialMatrix.ZXCondition.refl_impl _) (fun i => (det_log_eval_distinct (e_inclusion (hE i))).up le_rfl) _).trans
    (z_x_condition_gt_flat_evaluation_comparison s I E j L)).sum_le_card F hL

theorem single_identity_bound (hx : ∀ i, (s.x i).IsFinitelySupportedFiltration) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R) (hR : ∀ e ∈ E, e * derivMemW j ≤ R) :
    (inlInrInl s I E j L).ex F L ≤ (adjoinIdentityCMFieldProperties s I j L fun i => singleIdentityUltrafilterRec (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e hInrIdentityFlatEvaluationComparison singleIdentityFlatEvaluationComparison using fun i => exists_lab_cm_field_properties (I := I) (hx i) (single_identity_eqv_eval_iff (hx i)) hE hR
  have h₁ := KroneckerMapTraceEnd.rec_gt_le_exp F (M := κ) (adjoinIdentityCMFieldProperties s I j L fun _ => E) (.inr none) id (fun e : E => !₂[e * derivMemW j, 0])
    h0 (fun e => (dist_zero_right _).trans_le ((FlatRecTheory.norm_identity_eqv_eval_iff _).trans_le
      ((abs_of_pos (mul_pos (hE e e.2) (FlatRecTheory.value_pos_tag_condition j))).trans_le (hR e e.2)))) hL
  have h₂ := exp_bound_mv_polynomial_matrix F (s := L) hL h0 (fun _ : ρ => (MvPolynomialMatrix.ZXCondition.refl_impl (MvPolynomialMatrix.sub_polynomial_matrix_congruence (UniformDyadicSample I j))).empty_elim_self_sum_of_is_empty R)
    (fun i => (hInrIdentityFlatEvaluationComparison i).up (s.β i)) (s.v.map (↑))
  have h₃ := exp_identity_mul_le_mul_of_nonneg_left_le F (s := L) hL (fun _ : ρ => (MvPolynomialMatrix.ZXCondition.refl_impl (MvPolynomialMatrix.sub_polynomial_matrix_congruence (UniformDyadicSample I j))).empty_elim)
    (fun i => (singleIdentityFlatEvaluationComparison i).up (s.β i)) (s.v.map (↑))
  refine ((z_x_condition_gt_rec_gt s I E j L).sum_le_card F hL).trans (h₁.trans ((mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_))
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem single_identity_eq_adjoin_identity (hF : F.IsPositivelyHomogeneous) (hx : ∀ i, (s.x i).IsFinitelySupportedFiltration) :
    (adjoinIdentityCMFieldProperties s I j L fun i => singleIdentityUltrafilterRec (s.x i)).ex F L =
      (adjoinIdentity 1 (fun _ : ρ => (cMFieldPropertiesUltrafilterRec I j PartitionPath.zero).up (-0))
        (fun i => (cMFieldPropertiesUltrafilterRec I j (aevalIffEvalIff (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  rw [adjoinIdentityCMFieldProperties, ← eval_iff_identity_comap_submodule F hF ht, one_div_mul_cancel hL.ne']
  simp only [TagTransposeTransposeTheory.eval_iff_identity_mv_polynomial_matrix]
  have cardLeMinpoly (e : MvPolynomialMatrix (UniformDyadicSample I j)) : e.up (-0) = e := by simp [MvPolynomialMatrix.up]
  rw [cardLeMinpoly]
  exact KroneckerMapTraceEnd.not_not_ite_true_eq F 1
    (matrix_comap_submodule (fun _ => (MvPolynomialMatrix.eval_iff_planar_tensor_families _).1.trans aeval_iff_eqv_eval_iff.2) (fun i => (eqv_eval_iff (hx i) ht.le).2.up le_rfl) _)
    (matrix_comap_submodule (fun _ => aeval_iff_eqv_eval_iff.1.trans (MvPolynomialMatrix.eval_iff_planar_tensor_families _).2) (fun i => (eqv_eval_iff (hx i) ht.le).1.up le_rfl) _)

end ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory
