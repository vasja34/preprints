-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesGt
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProdConstOneEmpty
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat)

private theorem exp_bound_tag_kronecker_map {x R c G : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c) (hG : 0 < G) :
    x * Real.exp (Real.pi * R * c / G) ≤ x * Real.exp (7 * R * c / G) := by
  have : Real.pi ≤ 7 := Real.pi_le_four.trans (by norm_num)
  gcongr

theorem adjoin_identity_matrix {s R G : ℝ} (hG : 0 < G) (b : κ → MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A) (m : Matrix κ ι ℚ) (b' : κ' → MvPolynomialMatrix B)
    (a' : ι' → MvPolynomialMatrix B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R) (hb : ∀ k, (b k).idealMembership ≤ R) (ha : ∀ i, (a i).idealMembership ≤ R)
    (hb' : ∀ k, (b' k).idealMembership ≤ R) (ha' : ∀ i, (a' i).idealMembership ≤ R) [Nonempty A] [Nonempty B] :
    let P := (adjoinIdentity s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) :=
  ⟨ProdConstOnePropextTheory.adjoin_identity_bound F b a m b' a' m' hG, (ProdConstOnePropextTheory.adjoin_identity_bound_product_submodules_gt F b a m b' a' m' hG hR
    (fun k l => ((b k).norm_bound_in_proof_comap_submodule l).trans (hb k)) (fun i l => ((a i).norm_bound_in_proof_comap_submodule l).trans (ha i))
    (fun k l => ((b' k).norm_bound_in_proof_comap_submodule l).trans (hb' k)) fun i l => ((a' i).norm_bound_in_proof_comap_submodule l).trans (ha' i)).trans
    (exp_bound_tag_kronecker_map (mul_nonneg (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..) (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..)) hR
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) hG)⟩

theorem mul_identity_planar_tensor_families (s G : ℝ) (t u : MvPolynomialMatrix A) (t' u' : MvPolynomialMatrix B) :
    (evalEqZero s (t.mul t') (u.mul u')).ex F G = (evalEqZero s t u).ex F G * (evalEqZero s t' u').ex F G :=
  ProdConstOnePropextTheory.mul_identity_planar_tensor_families F s G t u t' u'
theorem adjoin_identity_eq_exp_tag_kronecker_map (s G c d : ℝ) (b : κ → MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (adjoinIdentity s b a m).ex F G := add_comm d c ▸ adjoin_identity_eq_exp F b a m d c
theorem product_submodules_eq_prod {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)] (s G : ℝ)
    (t u : ∀ p, MvPolynomialMatrix (A p)) :
    (evalEqZero s (MvPolynomialMatrix.productSubmodules t) (MvPolynomialMatrix.productSubmodules u)).ex F G = ∏ p, (evalEqZero s (t p) (u p)).ex F G := ProdConstOnePropextTheory.product_submodules_eq_prod F s G t u
theorem product_submodules_gt {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G) (t : MvPolynomialMatrix A)
    (a : ι → MvPolynomialMatrix A) : (adjoinIdentity s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (adjoinIdentity s (fun _ : Unit => MvPolynomialMatrix.productSubmodules fun _ : P => t) (fun f : P → ι => MvPolynomialMatrix.productSubmodules fun p => a (f p))
        fun _ _ => 1).ex F G := ProdConstOnePropextTheory.product_submodules_gt F hG t a
theorem z_x_condition_shift (s s' : ℝ) (t u : MvPolynomialMatrix A) :
    (evalEqZero (s + s') t u).ZXCondition ((evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).mul ((evalEqZero s' t (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).shift !₂[0, s])) :=
  ProdConstOnePropextTheory.z_x_condition_shift s s' t u

theorem z_x_condition_shift_tag_kronecker_map (s : ℝ) (τ u : MvPolynomialMatrix A) : (evalEqZero s τ u).ZXCondition ((evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).mul
    ((evalEqZero 0 τ (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).shift !₂[0, s])) := by
  simpa only [add_zero] using z_x_condition_shift s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)] {𝒰 : Filter S} [𝒰.NeBot]
  {s : ℝ} {u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {u' : C' → ∀ σ, MvPolynomialMatrix (ℬ σ)} {t' : R' → ∀ σ, MvPolynomialMatrix (ℬ σ)}

theorem TagMatrixConditionKroneckerTrace.mul (hs : 0 < s) {r : CardMonoCondition C R} {r' : CardMonoCondition C' R'} {r₂ : CardMonoCondition (C × C') (R × R')} (h : TagMatrixConditionKroneckerTrace F 𝒰 s u t r)
    (h' : TagMatrixConditionKroneckerTrace F 𝒰 s u' t' r')
    (h₂ : TagMatrixConditionKroneckerTrace F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t) (hu' : TendstoIdealMembershipCondition 𝒰 u') (ht' : TendstoIdealMembershipCondition 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, ha, hb⟩ := RpowSumBoolTheory.tendsto_bound_exponential_column_bounds hu ht (fun i => (a i).c) fun k => (b k).c
  obtain ⟨ρ', hLamBoundDataAt, h0Impl, ha', hb'⟩ := RpowSumBoolTheory.tendsto_bound_exponential_column_bounds hu' ht' (fun i => (a' i).c) fun k => (b' k).c
  have hP := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← TagTransposeTransposeTheory.add_identity_mv_polynomial_matrix] at hP
  have hQ := (h b a m).mul (h' b' a' m')
  refine NNReal.coe_injective (le_antisymm ?_ ?_)
  · refine le_of_tendsto_of_tendsto hP (RpowSumBoolTheory.tendsto_gt_exp (s := s) hQ (by simpa using hρ.add hLamBoundDataAt)
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ')))) ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact ProdConstOnePropextTheory.adjoin_identity_bound_product_submodules_gt F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (h0Impl σ))
      (fun k l => (hb σ k l).trans (le_add_of_nonneg_right (h0Impl σ)))
      (fun i l => (ha σ i l).trans (le_add_of_nonneg_right (h0Impl σ)))
      (fun k l => (hb' σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      fun i l => (ha' σ i l).trans (le_add_of_nonneg_left (h0 σ))
  · refine le_of_tendsto_of_tendsto hQ hP ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact ProdConstOnePropextTheory.adjoin_identity_bound F _ _ m _ _ m' hs

private theorem TagMatrixConditionKroneckerTrace.elim_nn_real (hs : 0 < s) {r : CardMonoCondition C R} (h : TagMatrixConditionKroneckerTrace F 𝒰 s u t r) {τ t₀ : R} {ρ : S → ℝ}
    (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) (hY : ∀ᶠ σ in 𝒰, ∃ Y : KroneckerMapTraceEnd, Y.T ≠ 0 ∧ Y.zModMaskRightNeZeroOfMul F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧ (t τ σ).ZXCondition (ProdConstOnePropextTheory.comapSubmodulePolynomialEndomorphisms (t t₀ σ) Y)) : r.TagMatrixConditionTagPreorder τ t₀ := by
  intro ι κ _ _ b a m c
  have e (k : R) (σ) : (fun o : Option κ => (t (o.elim ⟨k, c⟩ b).c σ).up (-(s * (o.elim ⟨k, c⟩ b).h))) =
      fun o => o.elim ((t k σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) :=
    funext fun o => by cases o <;> rfl
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (h _ a m)
    (RpowSumBoolTheory.tendsto_gt_exp (s := s) (h _ a m) hρ (Real.log 2)) ?_)
  filter_upwards [hY] with σ ⟨Y, hY, hvImpl, hq, hi⟩
  rw [e, e]
  refine (ProdConstOnePropextTheory.adjoin_identity_bound_prod_const_one_empty F hi hY (h0 σ) hq hs ..).trans (mul_le_mul_of_nonneg_right
    ((matrix_comap_submodule ?_ (fun _ => MvPolynomialMatrix.ZXCondition.refl_impl _) m).sum_le_card F hs) (Real.exp_pos _).le)
  rintro (_ | k)
  exacts [(MvPolynomialMatrix.ZXCondition.refl_impl _).up (add_le_of_nonpos_right hvImpl), MvPolynomialMatrix.ZXCondition.refl_impl _]

omit [𝒰.NeBot] in
private theorem z_mod_distinct_tag_kronecker_map {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (MvPolynomialMatrix.sub_polynomial_matrix_congruence _).ZXCondition (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).mvPolynomialIteFalseRify F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : KroneckerMapTraceEnd, Y.T ≠ 0 ∧ Y.zModMaskRightNeZeroOfMul F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).idealMembership) ∧ (t τ σ).ZXCondition (ProdConstOnePropextTheory.comapSubmodulePolynomialEndomorphisms (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₀ hg
  obtain ⟨Y, hY, hvImpl, hq, h⟩ := ProdConstOnePropextTheory.pderiv_eq_aeval F (t τ σ) (t τ σ).value_nonneg_planar_tensor_families (t τ σ).norm_bound_in_proof_comap_submodule
  exact ⟨Y, hY, hvImpl.trans_le hg, hq, h.trans (ProdConstOnePropextTheory.comap_submodule_zx_condition_polynomial_endomorphisms h₀ Y)⟩

theorem TagMatrixConditionKroneckerTrace.inr_extend_cond (hs : 0 < s) {r : CardMonoCondition C R} (h : TagMatrixConditionKroneckerTrace F 𝒰 s u t r) (ht : TendstoIdealMembershipCondition 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (MvPolynomialMatrix.sub_polynomial_matrix_congruence _).ZXCondition (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).mvPolynomialIteFalseRify F ≤ 0) : r.TagMatrixConditionTagPreorder τ t₀ :=
  h.elim_nn_real F hs (ht τ) (fun σ => (t τ σ).value_nonneg_planar_tensor_families) (z_mod_distinct_tag_kronecker_map F h₀ hg)

theorem TagMatrixConditionKroneckerTrace.extend_cond_aeval_iff_adjoin_identity (hs : 0 < s) {lamSubmodule : C → ∀ σ, MvPolynomialMatrix (𝒜 σ × ℬ σ)} {r₂ : CardMonoCondition C (R × R')}
    (h : TagMatrixConditionKroneckerTrace F 𝒰 s lamSubmodule (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : TendstoIdealMembershipCondition 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (MvPolynomialMatrix.sub_polynomial_matrix_congruence _).ZXCondition (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).mvPolynomialIteFalseRify F ≤ 0) (k : R') :
    r₂.TagMatrixConditionTagPreorder (τ, k) (t₀, k) :=
  h.elim_nn_real F hs (ht τ) (fun σ => (t τ σ).value_nonneg_planar_tensor_families) ((z_mod_distinct_tag_kronecker_map F h₀ hg).mono
    fun _ ⟨Y, hY, hvImpl, hq, hi⟩ => ⟨Y, hY, hvImpl, hq, (hi.mul (MvPolynomialMatrix.ZXCondition.refl_impl _)).trans (ProdConstOnePropextTheory.comap_submodule_zx_condition ..)⟩)
theorem TagMatrixConditionKroneckerTrace.extend_cond_aeval_iff_planar_tensor_families (hs : 0 < s) {lamSubmodule : C → ∀ σ, MvPolynomialMatrix (𝒜 σ × ℬ σ)} {r₂ : CardMonoCondition C (R × R')}
    (h : TagMatrixConditionKroneckerTrace F 𝒰 s lamSubmodule (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : TendstoIdealMembershipCondition 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (MvPolynomialMatrix.sub_polynomial_matrix_congruence _).ZXCondition (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).mvPolynomialIteFalseRify F ≤ 0) (k : R) :
    r₂.TagMatrixConditionTagPreorder (k, τ) (k, t₀) :=
  h.elim_nn_real F hs (ht τ) (fun σ => (t' τ σ).value_nonneg_planar_tensor_families) ((z_mod_distinct_tag_kronecker_map F h₀ hg).mono
    fun _ ⟨Y, hY, hvImpl, hq, hi⟩ => ⟨Y, hY, hvImpl, hq, ((MvPolynomialMatrix.ZXCondition.refl_impl _).mul hi).trans (ProdConstOnePropextTheory.comap_submodule_zx_condition_planar_tensor_families ..)⟩)

theorem PreorderMatrixColTagData.TagMatrixConditionTagPreorder.tag_transpose {r : CardMonoCondition C R} {u u₀ : C} (h : r.matrixGeneralLinearGroup.TagMatrixConditionTagPreorder u u₀) : r.TagMatrixCondition u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [TagTransposeTransposeTheory.matrix_transpose_transpose_eq] using TagTransposeTransposeTheory.tag_transpose_add_identity h b a m c

end ArithmeticProofFramework.FlatRealization
