-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ApproxDivLeDivRight
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IoiIicInterIoi

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.ClassDefReducibilityWarnTheory
open PartitionPath ContinuousDifferentiableCondition


section General
variable {N N' : Type} [CoordinateAlphabet N] [DecidableEq N] [CoordinateAlphabet N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : PartitionPath N} {A A' : SampleSpace N' → SampleSpace N}

def setoidComap (A : SampleSpace N' → SampleSpace N) (x : PartitionPath N) : PartitionPath N' := aevalEqRange fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem monotone_setoid (A : SampleSpace N' → SampleSpace N) : Monotone (Setoid.comap A : SamplePartition N → SamplePartition N') :=
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem setoid_comap_is_filtration_on (h : x.IsFiltrationOn I) (hA : coordinatePartition J ≤ Setoid.comap A (coordinatePartition I)) :
    (setoidComap A x).IsNonnegativeFiltration ∧ (setoidComap A x).IsFiltrationOn J := by
  refine neg_ite_eq_left ((monotone_setoid A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (monotone_setoid A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem restrict_eq_a (I : Finset N) (b : (n : I) → Fin (CoordinateAlphabet.size (n : N))) :
    (fun n : I => extendByZero I b n) = b := funext fun n => dite_eq_left n.2

theorem valuation_bound_iff_setoid_comap {ω : SampleSpace N} {b : (n : I) → Fin (CoordinateAlphabet.size (n : N))} :
    coordinatePartition I ω (extendByZero I b) ↔ (fun n : I => ω n) = b := by
  rw [coordinatePartition, Setoid.ker_def, restrict_eq_a]

theorem valuation_bound_gt (I : Finset N) (ω : SampleSpace N) : coordinatePartition I ω (extendByZero I fun n => ω n) :=
  valuation_bound_iff_setoid_comap.2 rfl

omit [DecidableEq N] in
theorem setoid_eq_quotient_setoid_comap (J : Finset N') (A : SampleSpace N' → SampleSpace N) (Y : SamplePartition N) :
    partitionEntropy J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extendByZero J a)) := by
  rw [size_gt_quotient]
  exact le_antisymm_unfold_eq fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem setoid_eq_quotient (J : Finset N') (A A' : SampleSpace N' → SampleSpace N) (Y : SamplePartition N) :
    partitionEntropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - partitionEntropy J (Setoid.comap A' Y) =
      negMulLogNegMulLogHright (fun a => Quotient.mk Y (A (extendByZero J a))) fun a => Quotient.mk Y (A' (extendByZero J a)) := by
  rw [negMulLogNegMulLogHright, setoid_eq_quotient_setoid_comap J A', size_gt_quotient]
  congr 1
  refine le_antisymm_unfold_eq fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem size_le_completion_identity (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : SampleSpace N' → SampleSpace N) (Y : SamplePartition N), Y.IsSupportedOn I → sizeApproxDivLeDivRight J (fun ω => ¬ coordinatePartition I (A ω) (A' ω)) ≤ δ →
      completionIdentity J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_cont_continuous (Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have mulMemOfReal : ∀ A A' : SampleSpace N' → SampleSpace N, sizeApproxDivLeDivRight J (fun ω => ¬ coordinatePartition I (A ω) (A' ω)) ≤ δ →
      √(partitionEntropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - partitionEntropy J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, setoid_eq_quotient]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (extendByZero I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (valuation_bound_gt I _))).symm⟩)
      ((measure_real_mono_submodule_le fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := mulMemOfReal A A' hp
  have h₂ := mulMemOfReal A' A ((measure_real_mono_submodule_le fun a ne e => ne ((coordinatePartition I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [completionIdentity]
  linarith

theorem dist_bound_setoid_comap (m : GaussianSeedModel N') (h : x.IsFiltrationOn I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : SampleSpace N' → SampleSpace N), coordinatePartition J ≤ Setoid.comap A (coordinatePartition I) → coordinatePartition J ≤ Setoid.comap A' (coordinatePartition I) →
      sizeApproxDivLeDivRight J (fun ω => ¬ coordinatePartition I (A ω) (A' ω)) ≤ δ → dist (m.F (setoidComap A x)) (m.F (setoidComap A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := size_le_completion_identity (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine dist_le_mul_ioi_iic_inter_ioi m (setoid_comap_is_filtration_on h hA).1 (setoid_comap_is_filtration_on h hA').1 (setoid_comap_is_filtration_on h hA).2 (setoid_comap_is_filtration_on h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [setoidComap, setoidComap, ite_eq_right_not_ge_eq _ (pos.trans ht), ite_eq_right_not_ge_eq _ (pos.trans ht), this]
    rfl
  · rw [setoidComap, setoidComap, ite_eq_right_not_ge_eq _ ht, ite_eq_right_not_ge_eq _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem setoid_comap_identity (A : SampleSpace N' → SampleSpace N) (g : Equiv.Perm (SampleSpace N')) (x : PartitionPath N) :
    (setoidComap A x).move g = setoidComap (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [PartitionPath.move, setoidComap, aevalEqRange, ht, ite_true]
    exact (ElimCondition.elimInrPartitionPaths g).map_bot
  · rw [PartitionPath.move, setoidComap, setoidComap, ite_eq_right_not_ge_eq _ ht, ite_eq_right_not_ge_eq _ ht]; rfl

theorem setoid_comap_step_rank_integrals (J : Finset N') (A : SampleSpace N' → SampleSpace N) {Y : SamplePartition N} (hY : Y.IsSupportedOn I) :
    partitionEntropy J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : N)))) := by
  rw [setoid_eq_quotient_setoid_comap]
  refine (le_antisymm_le (Z := fun a (n : I) => A (extendByZero J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact log_bound_partition_paths _

theorem valuation_bound_eq_ioc (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {x' : PartitionPath N} (hx' : x'.IsNonnegativeFiltration) (h' : x'.IsFiltrationOn I) {L : ℝ}
    (hL : ∀ t, 0 < t → partitionEntropy I (x t) ≤ L) :
    entropyProfilePairing I x x' = ∫ r in Set.Ioc 0 L, sSup (aevalEqZeroIccSub I x r) * sSup (aevalEqZeroIccSub I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → partitionEntropy I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (aevalEqZeroIccSub I x r) * sSup (aevalEqZeroIccSub I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (aevalEqZeroIccSub I x r) * sSup (aevalEqZeroIccSub I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : aevalEqZeroIccSub I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => quotient_sound_le I (h.pos t ht), entropyProfilePairing,
    intervalIntegral.integral_of_le (partition_entropy_nonneg _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [submodule_identity_sum_mem_submodule hx h hr.1, submodule_identity_sum_mem_submodule hx' h' hr.1]

theorem antitone_on_gt_s_sup (h : x.IsFiltrationOn I) : AntitoneOn (fun r => sSup (aevalEqZeroIccSub I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (bdd_above_in_proof h hr) ⟨ht.1, le.trans ht.2⟩) (s_sup_nonneg r)

theorem s_sup_le_t (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (aevalEqZeroIccSub I x r) ≤ T := Real.sSup_le (fun _ ht => t_bound_sum_mem_submodule h hT hr ht) h₀

theorem size_identity_setoid_comap (A : SampleSpace N' → SampleSpace N) (hA' : coordinatePartition J ≤ Setoid.comap A' (coordinatePartition I)) :
    ∃ h, Renaming h J ∧ sizeApproxDivLeDivRight J (fun ω => ¬ coordinatePartition I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (CoordinateAlphabet.size (n : N)), |degreeOfEqMinpoly (fun a => (fun n : I => A (extendByZero J a) n) = b) -
        degreeOfEqMinpoly fun a => (fun n : I => A' (extendByZero J a) n) = b| := by
  obtain ⟨e, he⟩ := sum_identity_exists_cont_continuous (fun a (n : I) => A (extendByZero J a) n) fun a (n : I) => A' (extendByZero J a) n
  obtain ⟨h, supportEqAlgebraMap, hh⟩ := move_identity_null_condition J e
  have key : ∀ a, ¬ coordinatePartition I (A (extendByZero J a)) (A' (h (extendByZero J a))) →
      (fun n : I => A' (extendByZero J (e a)) n) ≠ fun n : I => A (extendByZero J a) n := fun a ne eq => by
    have h₁ : coordinatePartition J (h (extendByZero J a)) (extendByZero J (e a)) :=
      valuation_bound_iff_setoid_comap.2 (funext fun n => by rw [hh, restrict_eq_a])
    have h₂ : coordinatePartition I (A' (extendByZero J (e a))) (A (extendByZero J a)) := eq
    exact ne ((coordinatePartition I).symm ((coordinatePartition I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, supportEqAlgebraMap.fderiv_identity, (measure_real_mono_submodule_le key).trans he⟩
end General

variable {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}

theorem pull_eq_approx (k : ℕ) (x : PartitionPath MixedAlphabetIndex) : x.pull k = setoidComap (MixedAlphabetIndex.approx k) x := rfl

theorem pull_submodule_card (k : ℕ) (h : x.IsFiltrationOn I) : (x.pull k).IsNonnegativeFiltration ∧ (x.pull k).IsFiltrationOn (MixedAlphabetIndex.submodule_card_power_estimates k I) :=
  setoid_comap_is_filtration_on h (valuation_bound_le_setoid subset_rfl)

theorem tendsto_approx (I : Finset MixedAlphabetIndex) (b : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    Tendsto (fun k => degreeOfEqMinpoly fun a => (fun n : I => MixedAlphabetIndex.approx k (extendByZero (MixedAlphabetIndex.submodule_card_power_estimates k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))) :=
  (tendsto_size I (extendByZero I b)).congr fun _ => propext_submodule_eq fun _ => valuation_bound_iff_setoid_comap

theorem tendsto_approx_setoid_comap {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : Renaming g I)
    (b : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    Tendsto (fun k => degreeOfEqMinpoly fun a => (fun n : I => g.symm (MixedAlphabetIndex.approx k (extendByZero (MixedAlphabetIndex.submodule_card_power_estimates k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))) := by
  refine (tendsto_size I (g (extendByZero I b))).congr fun k => propext_submodule_eq fun a => .trans ?_ valuation_bound_iff_setoid_comap
  exact ⟨fun e => by simpa using hg.fderiv_identity.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem tendsto_gt_submodule_card_setoid_comap {Y : SamplePartition MixedAlphabetIndex} (hY : Y.IsSupportedOn I) :
    Tendsto (fun k => partitionEntropy (MixedAlphabetIndex.submodule_card_power_estimates k I) (Setoid.comap (MixedAlphabetIndex.approx k) Y)) atTop (𝓝 (partitionEntropy I Y)) := by
  rw [size_gt_quotient I Y]
  refine (tendsto_gt_at_top_exists_cont_continuous _ (tendsto_approx I) fun b => Quotient.mk Y (extendByZero I b)).congr fun k => ?_
  rw [setoid_eq_quotient_setoid_comap]
  congr 1
  exact funext fun a => (Quotient.sound (hY (valuation_bound_gt I _))).symm

theorem submodule_card_identity (h : x.IsFiltrationOn I) {r : ℝ} (hr : r ∉ partitionEntropy I '' Set.range x) :
    ∀ᶠ k in atTop, aevalEqZeroIccSub (MixedAlphabetIndex.submodule_card_power_estimates k I) (x.pull k) r = aevalEqZeroIccSub I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, SamplePartition.IsSupportedOn Y I →
      (r ≤ partitionEntropy (MixedAlphabetIndex.submodule_card_power_estimates k I) (Setoid.comap (MixedAlphabetIndex.approx k) Y) ↔ r ≤ partitionEntropy I Y) := fun Y hY => by
    by_cases on : SamplePartition.IsSupportedOn Y I
    · rcases lt_or_gt_of_ne (show r ≠ partitionEntropy I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((tendsto_gt_submodule_card_setoid_comap on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((tendsto_gt_submodule_card_setoid_comap on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k hcovInProof => absurd hcovInProof on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [pull_eq_approx, setoidComap, ite_eq_right_not_ge_eq _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem coeff_distinct (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem tendsto_gt_submodule_card (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    Tendsto (fun k => entropyProfilePairing (MixedAlphabetIndex.submodule_card_power_estimates k I) (x.pull k) (x'.pull k)) atTop (𝓝 (entropyProfilePairing I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))
  obtain ⟨T, hT, top, top'⟩ := coeff_distinct h h'
  have bound : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFiltrationOn I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (aevalEqZeroIccSub (MixedAlphabetIndex.submodule_card_power_estimates k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (s_sup_nonneg r)]
    exact s_sup_le_t (pull_submodule_card k hy).2.mono hT.le (by rw [pull_eq_approx, setoidComap, ite_eq_right_not_ge_eq _ hT, e]; rfl) hr
  have measurableGtENNReal : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFiltrationOn I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (aevalEqZeroIccSub (MixedAlphabetIndex.submodule_card_power_estimates k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((antitone_on_gt_s_sup (pull_submodule_card k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [valuation_bound_eq_ioc (L := L) hx h hx' h' fun t ht => setoid_comap_step_rank_integrals I id (h.pos t ht)]
  simp only [fun k => valuation_bound_eq_ioc (L := L) (pull_submodule_card k h).1 (pull_submodule_card k h).2 (pull_submodule_card k h').1
    (pull_submodule_card k h').2 fun t ht => by rw [pull_eq_approx, setoidComap, ite_eq_right_not_ge_eq _ ht]; exact setoid_comap_step_rank_integrals _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (measurableGtENNReal h k).mul (measurableGtENNReal h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (partitionEntropy I)).union (h'.finite.image (partitionEntropy I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [submodule_card_identity h hr.1, submodule_card_identity h' hr.2] with k e e'
    rw [e, e']

theorem equiv_gt_size {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (SampleSpace BinaryIndex), (∀ k, Renaming (h k) (MixedAlphabetIndex.submodule_card_power_estimates k I)) ∧
      Tendsto (fun k => sizeApproxDivLeDivRight (MixedAlphabetIndex.submodule_card_power_estimates k I) fun ω =>
        ¬ coordinatePartition I (g.symm (MixedAlphabetIndex.approx k ω)) (MixedAlphabetIndex.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h supportEqAlgebraMap le using fun k => size_identity_setoid_comap (g.symm ∘ MixedAlphabetIndex.approx k)
    (valuation_bound_le_setoid (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((tendsto_approx_setoid_comap hg b).sub (tendsto_approx I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, supportEqAlgebraMap, squeeze_zero (fun k => value_nonneg_partition_paths _) le lim⟩

end ArithmeticProofFramework.ClassDefReducibilityWarnTheory
