-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GramRead
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialMatrixCongruence

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j : ℕ} {E E' : Finset ℝ}

private theorem erase_in_proof_eqv_eval_iff (h : RenamingConditionUniformDyadicSamples x E) (h' : RenamingConditionUniformDyadicSamples x E') {e : ℝ} (he : e ∉ E') :
    RenamingConditionUniformDyadicSamples x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu hNeInProof => H u (mem_erase.2 ⟨hNeInProof, hu⟩)
  by_cases hinImpl : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ hinImpl else hE u hu hu'
  obtain ⟨constantZeroNumberField, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using hinImpl
  obtain ⟨e', heImpl, hminImpl⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 heImpl).2
  have hMemFilterIdentityEqvEvalIff : e' ≤ t := hminImpl t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs constantZeroNumberField fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le constantZeroNumberField) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => hminImpl u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (constantZeroNumberField.trans hee'.le)) hMemFilterIdentityEqvEvalIff fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (constantZeroNumberField.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem e_membership_eqv_eval_iff (E : Finset ℝ) (h : RenamingConditionUniformDyadicSamples x E) :
    RenamingConditionUniformDyadicSamples x (E.filter fun e => ∀ E', RenamingConditionUniformDyadicSamples x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hallImpl : ∀ e ∈ E, ∀ E', RenamingConditionUniformDyadicSamples x E' → e ∈ E'
    · rwa [filter_true_of_mem hallImpl]
    push Not at hallImpl
    obtain ⟨e, heE, E', hEImpl, he⟩ := hallImpl
    have := ih (E.erase e) (erase_ssubset heE) (erase_in_proof_eqv_eval_iff h hEImpl he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' hEImpl)

theorem dite_eq_left_e_membership (h : RenamingConditionUniformDyadicSamples x E) : RenamingConditionUniformDyadicSamples x (singleIdentityUltrafilterRec x) := by
  have h' : ∃ E, RenamingConditionUniformDyadicSamples x E := ⟨E, h⟩
  rw [singleIdentityUltrafilterRec, dite_eq_left h']
  exact e_membership_eqv_eval_iff _ h'.choose_spec

theorem single_identity_eqv_eval_iff (hx : x.IsFinitelySupportedFiltration) : RenamingConditionUniformDyadicSamples x (singleIdentityUltrafilterRec x) := dite_eq_left_e_membership (exists_elim_inr_matrix hx).choose_spec

theorem e_inclusion (h : RenamingConditionUniformDyadicSamples x E) : singleIdentityUltrafilterRec x ⊆ E := by
  classical
  intro e he
  rw [singleIdentityUltrafilterRec, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem e_pos_in_proof {e : ℝ} (he : e ∈ singleIdentityUltrafilterRec x) : 0 < e := by
  by_cases h : ∃ E, RenamingConditionUniformDyadicSamples x E
  · exact (dite_eq_left_e_membership h.choose_spec).1 e he
  · simp [singleIdentityUltrafilterRec, dite_eq_right h] at he

theorem aeval_iff_eq_top_eqv_eval_iff {t : ℝ} (ht : 0 < t) : (PartitionPath.zero : PartitionPath BinaryIndex) t = ⊤ := by
  simp [PartitionPath.zero, PartitionPath.F, ht.not_ge]

theorem aeval_iff_eq_empty : singleIdentityUltrafilterRec PartitionPath.zero = ∅ :=
  subset_empty.1 (e_inclusion ⟨by simp, fun _ _ hs hst _ => by rw [aeval_iff_eq_top_eqv_eval_iff hs, aeval_iff_eq_top_eqv_eval_iff (hs.trans_le hst)]⟩)

theorem aeval_iff_eq_zero_eqv_eval_iff : ioiLogUniv PartitionPath.zero I j = 0 := by
  rw [ioiLogUniv, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [aeval_iff_eq_top_eqv_eval_iff ht, log_univ_eq_zero]]
  simp

private theorem eval_iff_image (h : RenamingConditionUniformDyadicSamples x E) {y : ℝ} (hy : 0 < y) :
    RenamingConditionUniformDyadicSamples (x.dilate y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem eval_iff_iff_eqv_eval_iff (hx : x.IsFinitelySupportedFiltration) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ singleIdentityUltrafilterRec (x.dilate y) ↔ e ∈ singleIdentityUltrafilterRec x := by
  have h₁ := eval_iff_image (single_identity_eqv_eval_iff hx) hy
  have h₂ := eval_iff_image (dite_eq_left_e_membership h₁) (inv_pos.2 hy)
  have hx' : (x.dilate y).dilate y⁻¹ = x := funext fun t => by
    rw [PartitionPath.dilate, PartitionPath.dilate, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', heImpl, h'⟩ := mem_image.1 (e_inclusion h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ heImpl
  · obtain ⟨e', heImpl, rfl⟩ := mem_image.1 (e_inclusion h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem eval_iff_eq_mul_eqv_eval_iff {y : ℝ} (hy : 0 < y) : ioiLogUniv (x.dilate y) I j = y * ioiLogUniv x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => logUnivUniformDyadicSamples (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [ioiLogUniv, PartitionPath.dilate, div_eq_mul_inv _ y, h]
  ring

theorem strict_mono_eq_univ (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem value_pos_tag_condition (j : ℕ) : 0 < derivMemW j := by unfold derivMemW; positivity

theorem pow_identity_tag_condition (j : ℕ) : derivMemW j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_gt_at_top_flat_evaluations : Tendsto (fun j : ℕ => derivMemW j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := value_pos_tag_condition j; positivity),
    ← sq, mul_pow, pow_identity_tag_condition]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem tendsto_at_top_tag_condition : Tendsto derivMemW atTop (𝓝 0) :=
  squeeze_zero (fun j => (value_pos_tag_condition j).le)
    (fun j => le_mul_of_one_le_right (value_pos_tag_condition j).le (le_add_of_nonneg_left j.cast_nonneg)) tendsto_gt_at_top_flat_evaluations

theorem ite_eq_right_not_ge_eq_eqv_eval_iff {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem union_bound (hd : Disjoint I I') (hx : TagCondition I x) (hx' : TagCondition I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |ioiLogUniv (x.add x') (I ∪ I') j - (ioiLogUniv x I j + ioiLogUniv x' I' j)| ≤ C * (derivMemW j * (j + 1)) := by
  obtain ⟨C, hC⟩ := subring_le_log_univ I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ singleIdentityUltrafilterRec x ∪ singleIdentityUltrafilterRec x' ∪ singleIdentityUltrafilterRec (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact e_pos_in_proof he
  obtain ⟨n, e, he, h0, hOneLeMulEqvEvalIff⟩ := strict_mono_eq_univ hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [succ_identity hp e he h0 (hOneLeMulEqvEvalIff ▸ (single_identity_eqv_eval_iff hp).mono subset_union_right hE),
    succ_identity hx.1.1 e he h0 (hOneLeMulEqvEvalIff ▸ (single_identity_eqv_eval_iff hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    succ_identity hx'.1.1 e he h0
      (hOneLeMulEqvEvalIff ▸ (single_identity_eqv_eval_iff hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (value_pos_tag_condition j))]
  calc _ ≤ derivMemW j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (value_pos_tag_condition j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have hstepImpl : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg hstepImpl, ite_eq_right_not_ge_eq_eqv_eval_iff hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) hstepImpl
    _ = _ := by rw [← sum_mul]; ring

theorem rec_gt_eqv_eval_iff (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    ImpCongrRightData (cMFieldPropertiesPlanarTensorFamilies I j x E) fun ω => Option.rec ω fun e => ω.lab (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem norm_identity_eqv_eval_iff (a : ℝ) : ‖(!₂[a, 0] : EuclideanPlane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem mul_bound_in_proof_eqv_eval_iff {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (cMFieldPropertiesPlanarTensorFamilies I j x E).idealMembership ≤ R * derivMemW j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (value_pos_tag_condition j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (value_pos_tag_condition j).le)
  · refine (norm_identity_eqv_eval_iff _).trans_le ?_
    rw [abs_mul, abs_of_pos (value_pos_tag_condition j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (value_pos_tag_condition j).le

theorem tendsto_gt_at_top_eqv_eval_iff (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) :
    Tendsto (fun j => (cMFieldPropertiesUltrafilterRec I j x).idealMembership) atTop (𝓝 0) := by
  have h := tendsto_at_top_tag_condition.const_mul (∑ e ∈ singleIdentityUltrafilterRec x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => MvPolynomialMatrix.value_nonneg_planar_tensor_families _) (fun j => mul_bound_in_proof_eqv_eval_iff (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem inl_in_proof_eqv_eval_iff {e : MvPolynomialMatrix (UniformDyadicSample I j)} {ψ} (he : ImpCongrRightData e ψ) (hd : ∀ l, e.d l = 0) (hw : e.finsuppStrictBound = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.MvPolynomialLenData :=
  ⟨z_x_condition_polynomial_matrix_congruence he (ImpCongrRightData.sub_polynomial_matrix_congruence _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    z_x_condition_polynomial_matrix_congruence (ImpCongrRightData.sub_polynomial_matrix_congruence _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem aeval_iff_eqv_eval_iff : (cMFieldPropertiesUltrafilterRec I j PartitionPath.zero).MvPolynomialLenData := by
  refine inl_in_proof_eqv_eval_iff (rec_gt_eqv_eval_iff _ _ _ _) ?_ (neg_eq_zero.2 aeval_iff_eq_zero_eqv_eval_iff) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [aeval_iff_eq_empty] at he

theorem eqv_in_proof_eqv_eval_iff : (cMFieldPropertiesUltrafilterRec I j x).matrixGeneralLinearGroup.Eqv (cMFieldPropertiesUltrafilterRec I j x) := by
  have hd : ∀ l, (cMFieldPropertiesUltrafilterRec I j x).matrixGeneralLinearGroup.d l = (cMFieldPropertiesUltrafilterRec I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [MvPolynomialMatrix.matrixGeneralLinearGroup, cMFieldPropertiesUltrafilterRec, cMFieldPropertiesPlanarTensorFamilies, recKroneckerTrace]
  exact ⟨z_x_condition_polynomial_matrix_congruence (rec_gt_eqv_eval_iff _ _ _ _).matrix_general_linear_group (rec_gt_eqv_eval_iff _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    z_x_condition_polynomial_matrix_congruence (rec_gt_eqv_eval_iff _ _ _ _) (rec_gt_eqv_eval_iff _ _ _ _).matrix_general_linear_group (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem eqv_eval_iff (hx : x.IsFinitelySupportedFiltration) {y : ℝ} (hy : 0 ≤ y) : (cMFieldPropertiesUltrafilterRec I j (aevalIffEvalIff x y)).Eqv ((cMFieldPropertiesUltrafilterRec I j x).evalIff y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((cMFieldPropertiesUltrafilterRec I j x).evalIff 0).MvPolynomialLenData :=
      inl_in_proof_eqv_eval_iff ((rec_gt_eqv_eval_iff _ _ _ _).eval_iff 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [aevalIffEvalIff, ite_eq_left le_rfl]
    exact ⟨aeval_iff_eqv_eval_iff.1.trans h.2, h.1.trans aeval_iff_eqv_eval_iff.2⟩
  rw [aevalIffEvalIff, ite_eq_right hy.not_ge]
  have hw : (cMFieldPropertiesUltrafilterRec I j (x.dilate y)).finsuppStrictBound = ((cMFieldPropertiesUltrafilterRec I j x).evalIff y).finsuppStrictBound :=
    (congrArg Neg.neg (eval_iff_eq_mul_eqv_eval_iff hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : singleIdentityUltrafilterRec x) (e' : singleIdentityUltrafilterRec (x.dilate y)), y * e = e' →
      ((cMFieldPropertiesUltrafilterRec I j x).evalIff y).d (some e) = (cMFieldPropertiesUltrafilterRec I j (x.dilate y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [MvPolynomialMatrix.evalIff, cMFieldPropertiesUltrafilterRec, cMFieldPropertiesPlanarTensorFamilies, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.dilate y e' = x e := fun e e' h => by
    rw [← h, PartitionPath.dilate, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((cMFieldPropertiesUltrafilterRec I j x).evalIff y).d none = 0 := smul_zero y
  have down : ∀ e' : singleIdentityUltrafilterRec (x.dilate y), ∃ e : singleIdentityUltrafilterRec x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (eval_iff_iff_eqv_eval_iff hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨z_x_condition_polynomial_matrix_congruence (rec_gt_eqv_eval_iff _ _ _ _) ((rec_gt_eqv_eval_iff _ _ _ _).eval_iff y) ?_ ?_ hw.le,
    z_x_condition_polynomial_matrix_congruence ((rec_gt_eqv_eval_iff _ _ _ _).eval_iff y) (rec_gt_eqv_eval_iff _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.lab (x.dilate y e') = ω'.lab (x.dilate y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (eval_iff_iff_eqv_eval_iff hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.lab (x e) = ω'.lab (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (eval_iff_iff_eqv_eval_iff hx hy).2 e.2⟩) (hd _ _ rfl).symm

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
