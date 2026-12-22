-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.SumMemSubmodule

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ClassDefReducibilityWarnTheory
open RadialMetricAction PartitionPath

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x x' : PartitionPath N}

def completionIdentity (I : Finset N) (Y Y' : SamplePartition N) : ℝ := √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y)

theorem completion_identity_nonneg (I : Finset N) (Y Y' : SamplePartition N) : 0 ≤ completionIdentity I Y Y' := by unfold completionIdentity; positivity

theorem completion_identity_eq_zero_ioi_iic_inter_ioi (I : Finset N) (Y : SamplePartition N) : completionIdentity I Y Y = 0 := by simp [completionIdentity]

theorem dist_eq_sub_ioi_iic_inter_ioi (m : GaussianSeedModel N) {Z Y : SamplePartition N} (hZImpl : Z.IsSupportedOn I) (le : Z ≤ Y) :
    dist (m.F (PartitionPath.F Z)) (m.F (PartitionPath.F Y)) = √(partitionEntropy I Z - partitionEntropy I Y) := by
  have hY : Y.IsSupportedOn I := hZImpl.trans le
  rw [((HasGaussianChainLaw.algebra_map_map_ring_hom m.mass le_top_imp_map m.normal).2.2 I _ _ (ite_eq_left_eval_iff hZImpl) (ite_eq_left_eval_iff hY)
    (entropy_pairing_of_le hZImpl le).1).2.1]
  have sq := valuation_bound_identity_partition_path (zero_le_one_move hZImpl) (zero_le_one_move hY)
  rw [(entropy_pairing_of_le hZImpl le_rfl).2, (entropy_pairing_of_le hY le_rfl).2, (entropy_pairing_of_le hZImpl le).2] at sq
  rw [← Real.sqrt_sq (show 0 ≤ entropyProfileDist I (PartitionPath.F Z) (PartitionPath.F Y) from Real.sqrt_nonneg _), sq]
  congr 1
  ring

theorem dist_le_real (m : GaussianSeedModel N) {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I) :
    dist (m.F (PartitionPath.F Y)) (m.F (PartitionPath.F Y')) ≤ completionIdentity I Y Y' := by
  have hZImpl : (Y ⊓ Y').IsSupportedOn I := le_inf hY hY'
  rw [completionIdentity, ← dist_eq_sub_ioi_iic_inter_ioi m hZImpl inf_le_left, ← dist_eq_sub_ioi_iic_inter_ioi m hZImpl inf_le_right, add_comm]
  exact dist_triangle_left _ _ _

def IoiConditionIoiIicInterIoi (x : PartitionPath N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem IoiConditionIoiIicInterIoi.mono {B B' : Finset ℝ} (h : IoiConditionIoiIicInterIoi x B) (le : B ⊆ B') : IoiConditionIoiIicInterIoi x B' :=
  fun s t hs hst hb => h s t hs hst fun b hb' => hb b (le hb')

omit [DecidableEq N] in
theorem exists_finite_to_finset (h : x.IsFiltrationOn I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ IoiConditionIoiIicInterIoi x B := by
  classical
  refine ⟨(h.finite.toFinset.image fun Y => sSup {r | x r = Y}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hb => ?_⟩
  by_contra ne
  have lt : ∀ r ∈ {r | x r = x s}, r < t := fun r hr =>
    not_le.1 fun htrImpl => ne (le_antisymm (h.mono hst) ((h.mono htrImpl).trans hr.le))
  have bdd : BddAbove {r | x r = x s} := ⟨t, fun r hr => (lt r hr).le⟩
  have hsbImpl : s ≤ sSup {r | x r = x s} := le_csSup bdd rfl
  rcases hb _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le hsbImpl⟩) with hlt | hle
  · exact hlt.not_ge hsbImpl
  · obtain ⟨ε, hε, left⟩ := h.left t
    obtain ⟨r, hr, hCardEqLeTrans⟩ := exists_lt_of_lt_csSup (s := {r | x r = x s}) ⟨s, rfl⟩
      ((sub_lt_self t hε).trans_le hle)
    exact ne (hr.symm.trans (left r ⟨hCardEqLeTrans, (lt r hr).le⟩))

omit [DecidableEq N] in
theorem IoiConditionIoiIicInterIoi.sum_mem_submodule_fin_inf {B : Finset ℝ} (h : IoiConditionIoiIicInterIoi x B) {a : ℝ} (ha : 0 ≤ a) :
    IoiConditionIoiIicInterIoi (sum_mem_submodule_fin_inf a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hb
  rw [ClassDefReducibilityWarnTheory.sum_mem_submodule_fin_inf, ite_eq_right_not_ge_eq _ hs, ite_eq_right_not_ge_eq _ (hs.trans_le hst)]
  refine h _ _ (by linarith) (by linarith) fun b hStepEqLeISup => ?_
  rcases eq_or_ne b a with rfl | ne
  · exact Or.inl (by linarith)
  · refine (hb (b - a) (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ne, hStepEqLeISup⟩))).imp ?_ ?_ <;>
      intro _ <;> linarith

omit [DecidableEq N] in
theorem IoiConditionIoiIicInterIoi.top_identity_ioi_iic_inter_ioi (h : IoiConditionIoiIicInterIoi x ∅) (on : x.IsFiltrationOn I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left _ _) (by simp)]
  exact top_le_iff.1 (hT.ge.trans (on.mono (le_max_right _ _)))

theorem integrable_on_eq_ioi_ioi_iic_inter_ioi {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have eq₁ : Set.EqOn (fun _ => c) f (Set.Ioc 0 a) := fun t ht => (first t ht.1 ht.2).symm
  have eq₂ : Set.EqOn g (fun t => f (t + a)) (Set.Ioi 0) := fun t ht => tail t ht
  have i₁ : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (by simp)).congr_fun eq₁ measurableSet_Ioc
  have pre : (· + a) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext t; simp
  have mp := measurePreserving_add_right (volume : Measure ℝ) a
  have emb := measurableEmbedding_addRight a
  have i₂ : IntegrableOn f (Set.Ioi a) := by
    rw [← mp.integrableOn_comp_preimage emb, pre]
    exact hg.congr_fun eq₂ measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i₁ i₂,
    ← setIntegral_congr_fun measurableSet_Ioc eq₁, ← mp.setIntegral_preimage_emb emb f, pre,
    Set.Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_congr_fun measurableSet_Ioi eq₂]
  simp [ha.le]

theorem integrable_on_le_ioi (m : GaussianSeedModel N) (n : ℕ) : ∀ {x x' : PartitionPath N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.IsNonnegativeFiltration → x'.IsNonnegativeFiltration → x.IsFiltrationOn I → x'.IsFiltrationOn I → IoiConditionIoiIicInterIoi x B → IoiConditionIoiIicInterIoi x' B →
    IntegrableOn (fun t => completionIdentity I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, completionIdentity I (x t) (x' t) := by
  have base : ∀ {x x' : PartitionPath N}, x.IsNonnegativeFiltration → x'.IsNonnegativeFiltration → x.IsFiltrationOn I → x'.IsFiltrationOn I → IoiConditionIoiIicInterIoi x ∅ → IoiConditionIoiIicInterIoi x' ∅ →
      IntegrableOn (fun t => completionIdentity I (x t) (x' t)) (Set.Ioi 0) ∧
        dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, completionIdentity I (x t) (x' t) := by
    intro x x' hx hx' h h' hB hB'
    have : x = x' := funext fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [hx.2 t ht, hx'.2 t ht]
      · rw [hB.top_identity_ioi_iic_inter_ioi h ht, hB'.top_identity_ioi_iic_inter_ioi h' ht]
    simp [this, completion_identity_eq_zero_ioi_iic_inter_ioi]
  induction n with
  | zero =>
    intro x x' B hn _ hx hx' h h' hB hB'
    obtain rfl : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact base hx hx' h h' hB hB'
  | succ n ih =>
    intro x x' B hn pos hx hx' h h' hB hB'
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact base hx hx' h h' hB hB'
    have mem := B.min'_mem ne
    have least := B.min'_le
    set a := B.min' ne
    have ha : 0 < a := pos a mem
    have first : ∀ {y : PartitionPath N}, IoiConditionIoiIicInterIoi y B → ∀ t, 0 < t → t ≤ a → y t = y a := fun hy t ht addBoundCls =>
      hy t a ht addBoundCls fun b hb => Or.inr (least b hb)
    obtain ⟨int, le⟩ := ih ((B.erase a).image (· - a))
      (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem mem]; omega))
      (fun b hb => by
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_erase] at hb'
        exact sub_pos.2 (lt_of_le_of_ne (least b' hb'.2) hb'.1.symm))
      (mono_finite_sum_mem_submodule h ha.le).1 (mono_finite_sum_mem_submodule h' ha.le).1 (mono_finite_sum_mem_submodule h ha.le).2 (mono_finite_sum_mem_submodule h' ha.le).2
      (hB.sum_mem_submodule_fin_inf ha.le) (hB'.sum_mem_submodule_fin_inf ha.le)
    obtain ⟨is_integral_iff, eq⟩ := integrable_on_eq_ioi_ioi_iic_inter_ioi (f := fun t => completionIdentity I (x t) (x' t)) (c := completionIdentity I (x a) (x' a)) ha
      (fun t ht addBoundCls => by rw [first hB t ht addBoundCls, first hB' t ht addBoundCls])
      (fun t ht => by rw [sum_mem_submodule_fin_inf, sum_mem_submodule_fin_inf, ite_eq_right_not_ge_eq _ ht, ite_eq_right_not_ge_eq _ ht]) int
    refine ⟨is_integral_iff, ?_⟩
    rw [eq, ha_pos_eq m hx h (a := ⟨a, ha.le⟩) ha (first hB), ha_pos_eq m hx' h' (a := ⟨a, ha.le⟩) ha (first hB')]
    refine (dist_bound _ _ _ _).trans (add_le_add ?_ le)
    exact (RadialMetricAction.dist_identity _ _ _).trans_le
      (mul_le_mul_of_nonneg_left (dist_le_real m (h.pos a ha) (h'.pos a ha)) ha.le)

theorem filter_le_dist (m : GaussianSeedModel N) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, completionIdentity I (x t) (x' t) := by
  obtain ⟨B, pos, hB⟩ := exists_finite_to_finset h
  obtain ⟨B', pos', hB'⟩ := exists_finite_to_finset h'
  exact (integrable_on_le_ioi m _ (B ∪ B') le_rfl (fun b hb => (Finset.mem_union.1 hb).elim (pos b) (pos' b))
    hx hx' h h' (hB.mono Finset.subset_union_left) (hB'.mono Finset.subset_union_right)).2

theorem dist_le_mul_ioi_iic_inter_ioi (m : GaussianSeedModel N) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → completionIdentity I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (filter_le_dist m hx hx' h h').trans ?_
  have le : ∫ t in Set.Ioi 0, completionIdentity I (x t) (x' t) ≤ ∫ t in Set.Ioi 0, (Set.Iic T).indicator (fun _ => ε) t := by
    refine integral_mono_of_nonneg (.of_forall fun t => completion_identity_nonneg _ _ _) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const (by simp [Set.Iic_inter_Ioi])
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rcases le_or_gt t T with htT | htT
      · simpa [htT] using close t ht
      · simp [htT.not_ge, top t htT, completion_identity_eq_zero_ioi_iic_inter_ioi]
  refine le.trans_eq ?_
  rw [integral_indicator measurableSet_Iic]
  simp [Set.Iic_inter_Ioi, hT]

end ArithmeticProofFramework.ClassDefReducibilityWarnTheory
