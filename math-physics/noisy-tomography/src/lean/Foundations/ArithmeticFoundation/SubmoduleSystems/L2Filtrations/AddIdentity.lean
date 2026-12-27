-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.MixedMoment

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]

theorem step_bound_in_proof_l2_filtration (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (convolution x y).step (a + b) := by
  rw [step_eq_iio_submodule_membership]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem infinite_place_le_log_height {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : convolution x y ≤ z := fun c => by
  rw [step_eq_iio_submodule_membership, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem inf_le_inf_step_bound_le {x x' y y' : L2Filtration L} (h : x ≤ x') (h' : y ≤ y') : convolution x y ≤ convolution x' y' :=
  infinite_place_le_log_height fun a b => (inf_le_inf (h a) (h' b)).trans (step_bound_in_proof_l2_filtration x' y' a b)

theorem const_eq_nat_abs_add_identity (x : L2Filtration L) (c : ℝ) : convolution x (const c) = x.shift c := by
  refine le_antisymm (infinite_place_le_log_height fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [const_eq_bot_comp_step h, inf_bot_eq]; exact bot_le
  · have := step_bound_in_proof_l2_filtration x (const c) (a - c) c
    rwa [const_eq_top_comp_step le_rfl, inf_top_eq, sub_add_cancel] at this

theorem nat_abs_bound_add_identity (x y : L2Filtration L) (c : ℝ) : convolution (x.shift c) y ≤ (convolution x y).shift c :=
  infinite_place_le_log_height fun a b => by
    rw [nat_abs_eq_step, nat_abs_eq_step, ← sub_add_eq_add_sub]
    exact step_bound_in_proof_l2_filtration x y (a - c) b

theorem nat_abs_identity_add_identity (x y : L2Filtration L) (c : ℝ) : convolution (x.shift c) y = (convolution x y).shift c := by
  refine le_antisymm (nat_abs_bound_add_identity x y c) fun a => ?_
  have := nat_abs_bound_add_identity (x.shift c) y (-c) (a - c)
  rwa [nat_abs_identity, add_neg_cancel, nat_abs_eq_x, nat_abs_eq_step, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) {a : ℝ}

theorem step_bound_in_proof_l2_filtrations {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem step_identity_add_identity {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (step_bound_in_proof_l2_filtrations h x ((hc c).2 le_rfl))

theorem step_eq_top_add_identity (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => step_bound_in_proof_l2_filtrations h x (ha b))

theorem step_eq_bot_add_identity (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem step_le_t {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [comp_step, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | hNeInProof
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, CompleteRankLattice.inf_le_inf_left_rel_bound_eq dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem monotone_id_eq_x (h : PrimesPminLogPminData id) (x : L2Filtration L) : comp id h x = x := by
  ext a; exact step_identity_add_identity h x fun _ => Iff.rfl

theorem eval_iff_eq_mul_gt (t : ℝ≥0) (h : PrimesPminLogPminData fun a => t * a) (x : L2Filtration L) : dilate t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [z_mod_eq_cone, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [const_eq_top_comp_step ha, step_eq_top_add_identity h x fun b => by simpa using ha]
    · rw [const_eq_bot_comp_step ha, step_eq_bot_add_identity h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [eval_iff_eq_step ht, step_identity_add_identity h x fun b => (div_le_iff₀' pos).symm]

theorem step_identity_le_max_left_eq (A : ℝ≥0) (h : PrimesPminLogPminData fun a => max (-A) (min A a)) (x : L2Filtration L) : truncate A x = comp _ h x := by
  ext a
  rw [step_identity]
  split_ifs with h₁ h₂
  · rw [step_eq_top_add_identity h x fun b => h₁.trans (le_max_left _ _)]
  · rw [step_identity_add_identity h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [step_eq_bot_add_identity h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem inl_bound_identity {δ θ : ℝ} (hδ : 0 < δ) (h : PrimesPminLogPminData fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : L2Filtration L) :
    discretize δ θ hδ x = comp _ h x := by
  ext a
  rw [inl_bound_eq_step, step_identity_add_identity h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem add_bound_add_identity {x y : L2Filtration L} {δ : ℝ} (h : x ≤ y.shift δ) : ∀ᵐ p ∂jointRankMeasure x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂jointRankMeasure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      measure_eq_step_mem_lp_gt_measure, joint_rank_measure_ici_prod_ici, ← nat_abs_eq_step, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem integrable_gt_prod_identity (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure x y) :=
  (mem_lp_gt_measure x y).integrable one_le_two

theorem integrable_gt_measure_matrix_identity (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.2) (jointRankMeasure x y) :=
  (mem_lp_gt_measure_l2_filtrations x y).integrable one_le_two

theorem measure_identity_first_moment (x y : L2Filtration L) : x.firstMoment = ∫ p, p.1 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_fst_joint_rank_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem measure_identity_model (x y : L2Filtration L) : y.firstMoment = ∫ p, p.2 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_snd_joint_rank_measure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem x_eq_y_shift_is_compl {x y : L2Filtration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  have le : ∀ᵐ p ∂jointRankMeasure x y, p.1 ≤ p.2 := by
    simpa using add_bound_add_identity (δ := 0) (by rwa [nat_abs_eq_x])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[jointRankMeasure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_gt_prod_identity x y) (integrable_gt_measure_matrix_identity x y) le]
    refine le_antisymm (integral_mono_ae (integrable_gt_prod_identity x y) (integrable_gt_measure_matrix_identity x y) le) ?_
    rwa [← measure_identity_first_moment, ← measure_identity_model]
  have b_gt : x.rankMeasure = y.rankMeasure := by
    rw [← map_fst_joint_rank_measure x y, ← map_snd_joint_rank_measure x y]
    exact Measure.map_congr eq
  ext a
  exact RealValuedLattice.a_eq_b_directed_partial_sups (h a) (by rw [← rank_measure_ici_eq_val_step, ← rank_measure_ici_eq_val_step, b_gt])

theorem add_identity_convolution (x y : L2Filtration L) : (convolution x y).firstMoment = x.firstMoment + y.firstMoment := by
  rw [firstMoment, add_identity_mul_mem_of_real, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_gt_prod_identity x y) (integrable_gt_measure_matrix_identity x y), ← measure_identity_first_moment, ← measure_identity_model]

theorem mono_measurable_eq {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : (comp φ h x).rankMeasure = x.rankMeasure.map φ := by
  have m := h.mono.measurable
  rw [rankMeasure, measure_identity_step_eq_indicator, rankMeasure, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem integrable_sub_membership {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : Integrable φ x.rankMeasure := by
  have := (mem_lp_in_proof (comp φ h x)).integrable one_le_two
  rw [mono_measurable_eq] at this
  exact this.comp_measurable h.mono.measurable

theorem card_eq_sum_neg_mul_log_hright {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : (comp φ h x).firstMoment = ∫ a, φ a ∂x.rankMeasure := by
  rw [firstMoment, mono_measurable_eq, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem add_identity_primes_pmin_log_pmin_data (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (V x : L2Filtration L) :
    convolution (comp φ hφ V) (convolution (comp ψ hψ V) x) = convolution (comp (φ + ψ) h V) x := by
  refine (x_eq_y_shift_is_compl (infinite_place_le_log_height fun u v => step_le_t h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (step_bound_in_proof_l2_filtrations hφ V le_rfl) (inf_le_inf_right _ (step_bound_in_proof_l2_filtrations  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (convolution (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (step_bound_in_proof_l2_filtration ..)
      _ ≤ (convolution (comp φ hφ V) (convolution (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := step_bound_in_proof_l2_filtration ..
      _ ≤ (convolution (comp φ hφ V) (convolution (comp ψ hψ V) x)).step (u + v) :=
        L2Filtration.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [add_identity_convolution, card_eq_sum_neg_mul_log_hright, Pi.add_apply]
    rw [integral_add (integrable_sub_membership hφ V) (integrable_sub_membership hψ V), add_assoc]

theorem add_identity_l2_filtrations (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (x : L2Filtration L) :
    convolution (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [const_eq_nat_abs_add_identity, nat_abs_eq_x] using add_identity_primes_pmin_log_pmin_data φ ψ hφ hψ h x (const 0)

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
