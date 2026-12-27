-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.PartitionStepFunctions.FoundationsLemmas
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace ArithmeticProofFramework.ClassDefReducibilityWarnTheory
open RadialMetricAction PartitionPath


variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x y w : PartitionPath N}

omit [DecidableEq N] in
theorem sup_eq_left_pos_eq (h : x.IsFiltrationOn I) {t : ℝ} (ht : 0 < t) : x.restrict I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem valuation_bound_identity_sum_mem_submodule (hx : x.IsNonnegativeFiltration) {t : ℝ} (ht : t ≤ 0) : x.restrict I t = coordinatePartition I := by
  rw [PartitionPath.restrict, hx.2 t ht, bot_sup_eq]

theorem valuation_bound_eq_bot (I : Finset N) : coordinatePartition I ⊓ outsidePartition I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then ElimCondition.valuation_bound_iff.1 e.1 n hn else ElimCondition.iff_elim_condition.1 e.2 n hn

def aevalEqRange (φ : ℝ → SamplePartition N) : PartitionPath N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem ite_eq_right_not_ge_eq (φ : ℝ → SamplePartition N) {t : ℝ} (ht : 0 < t) : aevalEqRange φ t = φ t := ite_eq_right ht.not_ge

theorem neg_ite_eq_left {φ : ℝ → SamplePartition N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).IsSupportedOn I) : (aevalEqRange φ).IsNonnegativeFiltration ∧ (aevalEqRange φ).IsFiltrationOn I := by
  have neg : ∀ t ≤ 0, aevalEqRange φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (aevalEqRange φ).IsFiltrationOn I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [ite_eq_right_not_ge_eq φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [ite_eq_right_not_ge_eq φ hs, ite_eq_right_not_ge_eq φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (ite_eq_right_not_ge_eq φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [ite_eq_right_not_ge_eq φ ht, ite_eq_right_not_ge_eq φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [ite_eq_right_not_ge_eq φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [PartitionPath.restrict, neg t ht, bot_sup_eq, valuation_bound_eq_bot]

def aevalEqZeroIccSub (I : Finset N) (x : PartitionPath N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ partitionEntropy I (x t)}

theorem t_bound_sum_mem_submodule (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ aevalEqZeroIccSub I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, top_eq_zero_disjoint_sdiff_le_top_eq] at h₂
  exact absurd hr h₂.not_gt

theorem bdd_above_in_proof (h : x.IsFiltrationOn I) {r : ℝ} (hr : 0 < r) : BddAbove (aevalEqZeroIccSub I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => t_bound_sum_mem_submodule h.mono hT hr ht⟩

theorem s_sup_nonneg (r : ℝ) : 0 ≤ sSup (aevalEqZeroIccSub I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem submodule_identity_sum_mem_submodule (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {r : ℝ} (hr : 0 < r) : x.entropyQuantile I r = sSup (aevalEqZeroIccSub I x r) := by
  rw [PartitionPath.entropyQuantile]
  rcases le_or_gt r (partitionEntropy I (coordinatePartition I)) with hle | hgt
  · have hsetImpl : {t | r ≤ partitionEntropy I (x.restrict I t)} = Set.Iic 0 ∪ aevalEqZeroIccSub I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [valuation_bound_identity_sum_mem_submodule hx ht, hle, ht]
      · simp [sup_eq_left_pos_eq h ht, aevalEqZeroIccSub, ht]
    rw [hsetImpl]
    rcases (aevalEqZeroIccSub I x r).eq_empty_or_nonempty with he | hNeInProof
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (bdd_above_in_proof h hr) hNeInProof, csSup_Iic]
      exact max_eq_right (s_sup_nonneg r)
  · congr 1
    ext t
    have h₁ : partitionEntropy I (x.restrict I t) < r := (quotient_sound_le I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [sup_eq_left_pos_eq h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem eval_iff_eq_mul_cone_ack_membership_ne (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.dilate ξ).entropyQuantile I r = ξ * x.entropyQuantile I r := by
  rw [PartitionPath.entropyQuantile, PartitionPath.entropyQuantile, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem two_step_condition_eq (m : GaussianSeedModel N) (hw : w.IsNonnegativeFiltration) (hx : x.IsNonnegativeFiltration) (hy : y.IsNonnegativeFiltration) (wxImpl : OnCommonChain I w x)
    (wyImpl : OnCommonChain I w y) (idealQuotient : OnCommonChain I x y)
    (h : ∀ r, 0 < r → w.entropyQuantile I r = x.entropyQuantile I r + y.entropyQuantile I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := HasGaussianChainLaw.algebra_map_map_ring_hom m.mass le_top_imp_map m.normal
  have key : ∀ {x y : PartitionPath N}, x.IsNonnegativeFiltration → y.IsNonnegativeFiltration → OnCommonChain I w x → OnCommonChain I x y →
      (∀ r, 0 < r → w.entropyQuantile I r = x.entropyQuantile I r + y.entropyQuantile I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy wxImpl idealQuotient h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have w2_impl := (wxImpl.eval_iff one_pos two_pos).1
    rw [PartitionPath.eval_iff_eq_x] at w2_impl
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (le_top_imp_map.scale hx two_pos) w2_impl).2.1,
      (two I _ _ hx hy idealQuotient).2.1, entropyProfileDist, entropyProfileDist]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (partition_entropy_nonneg _ _)] at hr
    rw [eval_iff_eq_mul_cone_ack_membership_ne x two_pos, h r hr.1]
    push_cast
    ring
  refine RadialMetricAction.w_identity_tendsto_fst_normal (key hx hy wxImpl idealQuotient h) ?_
  rw [key hy hx wyImpl idealQuotient.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem le_or_gt_inl (hw : Monotone w) (hx : x.IsNonnegativeFiltration) (hy : y.IsNonnegativeFiltration) (sSupPartitionPaths : x.IsFiltrationOn I) (sSupSumMemSubmodule : y.IsFiltrationOn I)
    (cardSubmodule : ∀ t, 0 < t → ∃ s, x t = w s) (expSymPowerSeries : ∀ t, 0 < t → ∃ s, y t = w s) : OnCommonChain I x y := by
  refine ⟨sSupPartitionPaths, sSupSumMemSubmodule, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [valuation_bound_identity_sum_mem_submodule hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [valuation_bound_identity_sum_mem_submodule hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := cardSubmodule s hs
  obtain ⟨t', ht'⟩ := expSymPowerSeries t ht
  rw [sup_eq_left_pos_eq sSupPartitionPaths hs, sup_eq_left_pos_eq sSupSumMemSubmodule ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def sum_mem_submodule_fin_inf (a : ℝ) (x : PartitionPath N) : PartitionPath N := aevalEqRange fun t => x (t + a)

theorem mono_finite_sum_mem_submodule (h : x.IsFiltrationOn I) {a : ℝ} (ha : 0 ≤ a) : (sum_mem_submodule_fin_inf a x).IsNonnegativeFiltration ∧ (sum_mem_submodule_fin_inf a x).IsFiltrationOn I := by
  refine neg_ite_eq_left (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem eval_iff_eq_top (Y : SamplePartition N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (PartitionPath.F Y).dilate a t = if t ≤ a then Y else ⊤ := by
  simp only [PartitionPath.dilate, PartitionPath.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem s_sup_identity_sum_mem_submodule (h : x.IsFiltrationOn I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (aevalEqZeroIccSub I x r) = sSup (aevalEqZeroIccSub I ((PartitionPath.F (x a)).dilate a) r) + sSup (aevalEqZeroIccSub I (sum_mem_submodule_fin_inf a x) r) := by
  have spanMemMatrixCondition : ∀ t, t ∈ aevalEqZeroIccSub I (sum_mem_submodule_fin_inf a x) r ↔ 0 < t ∧ r ≤ partitionEntropy I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [sum_mem_submodule_fin_inf, ite_eq_right_not_ge_eq _ ht]
  have hEvalIffIff : ∀ t, t ∈ aevalEqZeroIccSub I ((PartitionPath.F (x a)).dilate a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ partitionEntropy I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [eval_iff_eq_top _ ha ht]
    split_ifs with addBoundCls
    · simp [addBoundCls]
    · simp [addBoundCls, top_eq_zero_disjoint_sdiff_le_top_eq, hr]
  rcases le_or_gt r (partitionEntropy I (x a)) with hle | hgt
  · have head : aevalEqZeroIccSub I ((PartitionPath.F (x a)).dilate a) r = Set.Ioc 0 a := by
      ext t; simp [hEvalIffIff, hle]
    have ha' : a ∈ aevalEqZeroIccSub I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with addBoundCls | addBoundCls
      · linarith [s_sup_nonneg (I := I) (x := sum_mem_submodule_fin_inf a x) r]
      · have : t - a ∈ aevalEqZeroIccSub I (sum_mem_submodule_fin_inf a x) r := (spanMemMatrixCondition _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (bdd_above_in_proof (mono_finite_sum_mem_submodule h ha.le).2 hr) this]
    · have bdd := bdd_above_in_proof h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [spanMemMatrixCondition] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → partitionEntropy I (x t) < r := fun t ht => by
      rcases le_or_gt t a with addBoundCls | addBoundCls
      · rwa [first t ht addBoundCls]
      · exact (quotient_sound_le I (h.mono addBoundCls.le)).trans_lt hgt
    have e₁ : aevalEqZeroIccSub I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : aevalEqZeroIccSub I ((PartitionPath.F (x a)).dilate a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((hEvalIffIff t).1 ht).2
    have e₃ : aevalEqZeroIccSub I (sum_mem_submodule_fin_inf a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((spanMemMatrixCondition t).1 ht).2
    simp [e₁, e₂, e₃]

theorem ha_pos_eq (m : GaussianSeedModel N) (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (PartitionPath.F (x a))) ⊞₂ m.F (sum_mem_submodule_fin_inf a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((PartitionPath.F (x a)).dilate a).IsNonnegativeFiltration := le_top_imp_map.scale (ite_eq_left_eval_iff hY) ha'
  have hEvalIffIdentitySumMemSubmodule := (zero_le_one_move hY).dilate_of_pos ha'
  obtain ⟨tail, hTailMonoFinite⟩ := mono_finite_sum_mem_submodule h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (PartitionPath.F (x a)).dilate a t = x s := fun t ht => by
    rw [eval_iff_eq_top _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, sum_mem_submodule_fin_inf a x t = x s := fun t ht => ⟨t + a, ite_eq_right_not_ge_eq _ ht⟩
  rw [← ((HasGaussianChainLaw.algebra_map_map_ring_hom m.mass le_top_imp_map m.normal).2.1 _ (ite_eq_left_eval_iff hY)).2.2.2 a ha.ne']
  refine two_step_condition_eq m hx head tail (le_or_gt_inl h.mono hx head h hEvalIffIdentitySumMemSubmodule v₀ v₁)
    (le_or_gt_inl h.mono hx tail h hTailMonoFinite v₀ v₂)
    (le_or_gt_inl h.mono head tail hEvalIffIdentitySumMemSubmodule hTailMonoFinite v₁ v₂) fun r hr => ?_
  rw [submodule_identity_sum_mem_submodule hx h hr, submodule_identity_sum_mem_submodule head hEvalIffIdentitySumMemSubmodule hr, submodule_identity_sum_mem_submodule tail hTailMonoFinite hr, s_sup_identity_sum_mem_submodule h ha' first hr]

end ArithmeticProofFramework.ClassDefReducibilityWarnTheory
