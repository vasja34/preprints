-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ZMemRange
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize
public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AEqTop
public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.AddIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory

section len
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ}

theorem rel_identity_unit {A B K : M.toSubmoduleSystem.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hB le_sup_right, M.rel_add (le_inf hA hB) (inf_le_left : A ⊓ B ≤ A), M.rel_identity, M.rel_inf]
  ring

theorem rel_bound_matrix_unfold (A B S : M.toSubmoduleSystem.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  refine (M.rel_bound_trans _ (S ⊔ B) _).trans (add_le_add (M.rel_le_enn_real A S B) ?_)
  rw [M.rel_sup_left]

variable {A B S T : M.toSubmoduleSystem.Sub Unit} (W : SubReadSurjReadData M A B)

theorem rel_identity_le_length_append_of_length_eq_zero (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T :=
  W.rel_identity_le_length_append_of_length_eq_zero Unit S T (by rwa [SubmoduleSystem.Sub.n_identity]) (by rwa [SubmoduleSystem.Sub.n_identity]) (by rwa [SubmoduleSystem.Sub.n_identity])
    (by rwa [SubmoduleSystem.Sub.n_identity])

theorem read_identity (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T :=
  W.read_identity Unit S T (by rwa [SubmoduleSystem.Sub.n_identity]) (by rwa [SubmoduleSystem.Sub.n_identity]) (by rwa [SubmoduleSystem.Sub.n_identity])
    (by rwa [SubmoduleSystem.Sub.n_identity])

theorem read_eq_rel (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have bot : W.read Unit B = ⊥ := by simpa only [SubmoduleSystem.Sub.n_identity] using W.hReadEqBot Unit
  rw [FiniteMassSubmoduleSystem.sub_card_eq, FiniteMassSubmoduleSystem.rank, ← bot, rel_identity_le_length_append_of_length_eq_zero W hS hS' le_rfl (hS.trans hS')]

theorem sub_eq_rel_le_length_append_of_length_eq_zero (h : B ≤ A) : totalRank (W.N.Sub Unit) = (M.rel A B).toReal := by
  have top : W.read Unit A = ⊤ := by simpa only [SubmoduleSystem.Sub.n_identity] using W.hReadEqTop Unit
  rw [totalRank, ← top, read_eq_rel W h le_rfl]

theorem s_le_t_le_length_append_of_length_eq_zero (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← rel_identity_le_length_append_of_length_eq_zero W hS hS' hT hT', W.N.rel_eq_zero_of_le h])

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : CardMonoCondition E E}

section order
variable (ρ : PreorderSubMonotoneTagData r)

theorem le_sup_right_le (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.zMemRange e b a :=
  (ρ.is_glb_eq_mul _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem mul_bound_in_proof_le_length_append_of_length_eq_zero (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.zMemRange e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [mvPolynomialEqLam] using (ρ.is_glb_eq_mul ⟨0, 0⟩ (mvPolynomialEqLam 0 e) c b).1 ⟨y, hy, rfl⟩

theorem le_rfl_le (e : E) (b c : ℝ) : ρ.zMemRange e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using mul_bound_in_proof_le_length_append_of_length_eq_zero ρ e b c le_rfl

theorem add_bound_le_length_append_of_length_eq_zero (e : E) (b c : ℝ) : ρ.zMemRange e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using mul_bound_in_proof_le_length_append_of_length_eq_zero ρ e b (c + b) zero_le_one

theorem univ_le (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.zMemRange e b ⟨0, c⟩ ≤ ρ.zMemRange e b' ⟨0, c'⟩ :=
  ρ.univ_in_proof_reindex _ _ hc hb

theorem pow_identity_s_sup_bound (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) : ρ.zMemRange (y • e) (y * b) ⟨0, c⟩ = ρ.zMemRange e b ⟨0, c⟩ := by
  refine (ρ.is_glb_eq_mul _ _ _ _).unique ?_
  convert ρ.is_glb_eq_mul ⟨0, 0⟩ (mvPolynomialEqLam 0 e) c b using 1
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by simp only [mvPolynomialEqLam, smul_smul, mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    simp only [mvPolynomialEqLam, smul_smul, ← mul_assoc, div_mul_cancel₀ z hy.ne']

def computableGtTail (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem value_nonneg_le_length_append_of_length_eq_zero (e : E) (b : ℝ) : 0 ≤ computableGtTail ρ e b := ENNReal.toReal_nonneg

abbrev AddMonoidAlgebraCondition : Type 1 := SubReadSurjReadData ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r)
include h

theorem rel_eq_enn_real_le_length_append_of_length_eq_zero (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_identity, ρ.rel_eq_enn_real_reindex, h.ack_membership_eq_exp, sub_zero, sub_zero]

theorem rel_eq_one : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by simp [rel_eq_enn_real_le_length_append_of_length_eq_zero h]

theorem le_sup_right_in_proof : Nonempty (AddMonoidAlgebraCondition ρ) := prime_le_icc _ _ _ le_sup_right (by simp [rel_eq_one h])

theorem rel_distinct_z_mem_range (e : E) (b c : ℝ) : ρ.M.rel (ρ.zMemRange e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [rel_eq_enn_real_le_length_append_of_length_eq_zero h]; exact ENNReal.ofReal_ne_top) (ρ.M.rel_bound_enn_real (le_rfl_le ρ e b c) _)

theorem e_nn_real_eq_rel (e : E) (b : ℝ) : ENNReal.ofReal (computableGtTail ρ e b) = ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (rel_distinct_z_mem_range h ρ e b 0)

theorem antitone_in_proof_le_length_append_of_length_eq_zero (e : E) : Antitone (computableGtTail ρ e) := fun _ _ hb =>
  ENNReal.toReal_mono (rel_distinct_z_mem_range h ρ e _ 0) (ρ.M.rel_bound_enn_real (univ_le ρ e le_rfl hb) _)

theorem one_bound_le_length_append_of_length_eq_zero (e : E) (b : ℝ) : computableGtTail ρ e b ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_eq_one h ρ]
  exact ρ.M.rel_bound_enn_real (le_rfl_le ρ _ _ _) _

theorem le_length_append_of_length_eq_zero (e : E) (b : ℝ) : computableGtTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have := ρ.M.rel_bound_enn_real (add_bound_le_length_append_of_length_eq_zero ρ e b (-b)) (ρ.K ⟨0, 0⟩)
  rw [neg_add_cancel, rel_eq_enn_real_le_length_append_of_length_eq_zero h, add_comm, Real.exp_add] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

private theorem add_eq_rel (e : E) (b b' : ℝ) : computableGtTail ρ e b + computableGtTail ρ (-e) b' =
    (ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩ ⊔ ρ.zMemRange (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩ ⊓ ρ.zMemRange (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  rw [rel_identity_unit (le_sup_right_le ρ _ _ _) (le_sup_right_le ρ _ _ _),
    ENNReal.toReal_add (rel_distinct_z_mem_range h ρ _ _ _) (rel_distinct_z_mem_range h ρ _ _ _), computableGtTail, computableGtTail]

theorem one_le_add (e : E) (b : ℝ) : 1 ≤ computableGtTail ρ e b + computableGtTail ρ (-e) (-b) := by
  rw [add_eq_rel h, h.le_antisymm_sup_le_eq_z_mem_range, rel_eq_one h, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (rel_distinct_z_mem_range h ρ _ _ _) (ρ.M.rel_bound_enn_real inf_le_left _))]
  simp

theorem add_le_one_le_length_append_of_length_eq_zero (e : E) {b b' : ℝ} (hb : b' < b) : computableGtTail ρ e b + computableGtTail ρ (-e) (-b') ≤ 1 := by
  have indep : ρ.zMemRange e b ⟨0, 0⟩ ⊓ ρ.zMemRange (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.univ_bound_z_mem_range ρ e hb (fun _ : Unit => ⟨0, 0⟩) (fun _ : Unit => ⟨0, 0⟩)
  rw [add_eq_rel h, ρ.M.rel_eq_zero_of_le indep, add_zero]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_eq_one h ρ]
  exact ρ.M.rel_bound_enn_real (sup_le (le_rfl_le ρ _ _ _) (le_rfl_le ρ _ _ _)) _

theorem sub_le_exp (e : E) (b : ℝ) : 1 - computableGtTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have h₁ := one_le_add h ρ e b
  have h₂ := le_length_append_of_length_eq_zero h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at h₂
  linarith

variable {ρ} (W : AddMonoidAlgebraCondition ρ)

theorem sub_eq_one_le_length_append_of_length_eq_zero : totalRank (W.N.Sub Unit) = 1 := by rw [sub_eq_rel_le_length_append_of_length_eq_zero W le_sup_right, rel_eq_one h, ENNReal.toReal_one]

omit h in
theorem read_identity_le_length_append_of_length_eq_zero (e : E) (b : ℝ) : val (W.read Unit (ρ.zMemRange e b ⟨0, 0⟩)) = computableGtTail ρ e b :=
  read_eq_rel W (le_sup_right_le ρ _ _ _) (le_rfl_le ρ _ _ _)

omit h in
private theorem antitone_gt_read (e : E) : Antitone fun b => W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (univ_le ρ e le_rfl hb)

private theorem read_eq_iio (e : E) (b : ℝ) :
    W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.zMemRange e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb => antitone_gt_read W e (le_of_lt hb)) ?_
  obtain ⟨S, hS, hS', eq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.zMemRange e b' ⟨0, 0⟩))
  rw [SubmoduleSystem.Sub.n_identity] at hS hS'
  refine eq ▸ (W.read Unit).mono ((ρ.is_glb_identity h.matrixTagMatrixIccData _ _ _ _).2 ?_)
  rintro _ ⟨b', hb, rfl⟩
  exact s_le_t_le_length_append_of_length_eq_zero W hS hS' (le_sup_right_le ρ e b' ⟨0, 0⟩) (le_rfl_le ρ _ _ _) (eq ▸ iInf₂_le b' hb)

private theorem read_eq_top (e : E) : ⨆ b, W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) = ⊤ := by
  refine CompleteRankLattice.a_eq_top_l2_filtrations ?_
  have lim : Tendsto (fun b => 1 - Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_sub 1
  rw [sub_eq_one_le_length_append_of_length_eq_zero h]
  refine le_of_tendsto' lim fun b => le_trans ?_ (RealValuedLattice.strict_monotone_le_a_eq_top (le_iSup _ b))
  rw [read_identity_le_length_append_of_length_eq_zero]
  linarith [sub_le_exp h ρ e b]

private theorem read_eq_bot (e : E) : ⨅ b, W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) = ⊥ := by
  refine CompleteRankLattice.a_eq_bot_a_eq_top ?_
  have lim : Tendsto (fun b => Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (‖e‖ ^ 2 / 2))
  refine ge_of_tendsto' lim fun b => le_trans (RealValuedLattice.strict_monotone_le_a_eq_top (iInf_le _ b)) ?_
  rw [read_identity_le_length_append_of_length_eq_zero]
  exact le_length_append_of_length_eq_zero h ρ e b

omit h in
private theorem integrable_on_gt_exp (C : ℝ) : IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  have := (Real.GammaIntegral_convergent (s := 2) two_pos).const_mul C
  refine IntegrableOn.congr_fun this (fun a _ => ?_) measurableSet_Ioi
  norm_num
  ring

private theorem integrable_on_gt_ioi_le_length_append_of_length_eq_zero (e : E) : IntegrableOn (fun a => a * computableGtTail ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrable_on_gt_exp (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (antitone_in_proof_le_length_append_of_length_eq_zero h ρ e).measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (value_nonneg_le_length_append_of_length_eq_zero ρ e a))]
  exact mul_le_mul_of_nonneg_left (le_length_append_of_length_eq_zero h ρ e a) (le_of_lt ha)

private theorem integrable_on_gt_iio (e : E) : IntegrableOn (fun a => a * (1 - computableGtTail ρ e a)) (Iio 0) := by
  have int : IntegrableOn (fun a : ℝ => -a * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp a)) (Iio 0) := by
    simpa using (integrable_on_gt_exp (Real.exp (‖e‖ ^ 2 / 2))).comp_neg
  refine Integrable.mono' int
    (measurable_id.mul ((antitone_in_proof_le_length_append_of_length_eq_zero h ρ e).measurable.const_sub 1)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonpos (le_of_lt ha), Real.norm_of_nonneg (sub_nonneg.2 (one_bound_le_length_append_of_length_eq_zero h ρ e a))]
  exact mul_le_mul_of_nonneg_left (sub_le_exp h ρ e a) (neg_nonneg.2 (le_of_lt ha))

theorem read_gt_le_length_append_of_length_eq_zero (e : E) : IsL2Filtration fun b => W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) where
  anti := antitone_gt_read W e
  left := read_eq_iio h W e
  top := read_eq_top h W e
  bot := read_eq_bot h W e
  integrableOn_Ioi_mul_val := by simpa only [read_identity_le_length_append_of_length_eq_zero] using integrable_on_gt_ioi_le_length_append_of_length_eq_zero h e
  integrableOn_Iio_mul_sub_val := by simpa only [read_identity_le_length_append_of_length_eq_zero, sub_eq_one_le_length_append_of_length_eq_zero h] using integrable_on_gt_iio h e

def existsLogCard (e : E) : L2Filtration (W.N.Sub Unit) := L2Filtration.ofIsL2Filtration _ (read_gt_le_length_append_of_length_eq_zero h W e)

theorem step_eq_read (e : E) (b : ℝ) : (existsLogCard h W e).step b = W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) := rfl

theorem real_identity_le_length_append_of_length_eq_zero (e : E) (b : ℝ) : (existsLogCard h W e).rankMeasure.real (Ici b) = computableGtTail ρ e b := by
  rw [L2Filtration.rank_measure_ici_eq_val_step, step_eq_read, read_identity_le_length_append_of_length_eq_zero]

instance (e : E) : IsProbabilityMeasure (existsLogCard h W e).rankMeasure :=
  isProbabilityMeasure_iff_real.2 (by rw [L2Filtration.rank_measure_univ, sub_eq_one_le_length_append_of_length_eq_zero h])

instance (ξ η : E) : IsProbabilityMeasure (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [L2Filtration.measure_identity_mem_lp_gt_measure, sub_eq_one_le_length_append_of_length_eq_zero h])

end ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory
