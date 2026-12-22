-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimActCondition

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ElimCondition PartitionPath

structure AntiAntitoneLowAntiData {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace AntiAntitoneLowAntiData
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : AntiAntitoneLowAntiData fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : AntiAntitoneLowAntiData f) (hg : AntiAntitoneLowAntiData g) (φ : α → β → γ) : AntiAntitoneLowAntiData fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]

theorem map (hf : AntiAntitoneLowAntiData f) (φ : α → γ) : AntiAntitoneLowAntiData fun t => φ (f t) := hf.map₂ hf fun a _ => φ a

theorem aeval_eq_range (c : ℝ) : AntiAntitoneLowAntiData fun t : ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)

theorem computable_gt_is_saturated {f' : ℝ → α} (hf : AntiAntitoneLowAntiData f) (hf' : AntiAntitoneLowAntiData f') (c : ℝ) : AntiAntitoneLowAntiData fun t => if t ≤ c then f t else f' t := by
  classical
  convert (aeval_eq_range c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2

theorem comp (hf : AntiAntitoneLowAntiData f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : AntiAntitoneLowAntiData fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps : Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))

theorem ioc_identity_ioc_mem_nhds_le_finite (hf : AntiAntitoneLowAntiData f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩

end AntiAntitoneLowAntiData



variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N} {x x' : PartitionPath N} {Y Y' : ℝ → SamplePartition N}

theorem finite_filter_upwards (h : x.IsFiltrationOn I) : AntiAntitoneLowAntiData x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs

structure PropextCondition (I : Finset N) (Y : ℝ → SamplePartition N) : Prop where
  of_applyInProof : AntiAntitoneLowAntiData Y
  mono : Monotone Y
  on : ∀ t, (Y t).IsSupportedOn I
  low : ∃ t, Y t ≤ coordinatePartition I
  high : ∃ t, Y t = ⊤

def iocMemNhdsLE (I : Finset N) (Y : ℝ → SamplePartition N) : PartitionPath N := fun t => if t ≤ 0 then Y t ⊓ outsidePartition I else Y t

theorem subring_in_proof_ioc_mem_nhds_le_finite (x : PartitionPath N) (I : Finset N) (t : ℝ) : (x.restrict I t).IsSupportedOn I := le_sup_right

theorem y_identity_ioc_mem_nhds_le_finite (h : ∀ t, (Y t).IsSupportedOn I) : (iocMemNhdsLE I Y).restrict I = Y := by
  funext t
  rw [PartitionPath.restrict, iocMemNhdsLE]
  split_ifs
  exacts [valuation_bound_eq_y (h t), sup_eq_left.2 (h t)]

theorem x_identity_ioc_mem_nhds_le_finite (h : x.IsFiltrationOn I) : iocMemNhdsLE I (x.restrict I) = x := by
  funext t
  rw [iocMemNhdsLE]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem of_apply_valuation_bound (h : x.IsFiltrationOn I) : PropextCondition I (x.restrict I) where
  of_applyInProof := (finite_filter_upwards h).map (· ⊔ coordinatePartition I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := subring_in_proof_ioc_mem_nhds_le_finite x I
  low := h.low.imp fun t ht => by rw [PartitionPath.restrict, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [PartitionPath.restrict, ht, top_sup_eq]

theorem PropextCondition.move_in_proof (h : PropextCondition I Y) : (iocMemNhdsLE I Y).IsFiltrationOn I := by
  have of_applyInProof : AntiAntitoneLowAntiData (iocMemNhdsLE I Y) := (h.of_applyInProof.map (· ⊓ outsidePartition I)).computable_gt_is_saturated h.of_applyInProof 0
  refine ⟨fun s t st => ?_, of_applyInProof.finite, of_applyInProof.ioc_identity_ioc_mem_nhds_le_finite, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [iocMemNhdsLE, iocMemNhdsLE]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (bot_identity_elim_act_condition ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [iocMemNhdsLE, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [y_identity_ioc_mem_nhds_le_finite h.on, iocMemNhdsLE, ite_eq_left ht]

theorem PropextCondition.comp (h : PropextCondition I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    PropextCondition I fun t => Y (φ t) :=
  ⟨h.of_applyInProof.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩

theorem PropextCondition.degree_of_le_n (h : PropextCondition I Y) (h' : PropextCondition I' Y') : PropextCondition (I ∪ I') fun t => Y t ⊓ Y' t where
  of_applyInProof := h.of_applyInProof.map₂ h'.of_applyInProof (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := subring_in_proof_elim_act_condition (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => valuation_bound_iff.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [valuation_bound_iff.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      valuation_bound_iff.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩

theorem valuation_bound_gt_ioc_mem_nhds_le_finite {Z : SamplePartition N} (h : Z.IsSupportedOn I) (a b : ℝ) (hab : a ≤ b) :
    PropextCondition I fun t => if t ≤ a then coordinatePartition I else if t ≤ b then Z else ⊤ where
  of_applyInProof := (AntiAntitoneLowAntiData.const _).computable_gt_is_saturated ((AntiAntitoneLowAntiData.const _).computable_gt_is_saturated (AntiAntitoneLowAntiData.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem dite_eq_left_const_eq_ioc_mem_nhds_le_finite (Z : SamplePartition N) (I : Finset N) :
    F Z = iocMemNhdsLE I fun t => if t ≤ 0 then coordinatePartition I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, iocMemNhdsLE]
  split_ifs
  exacts [valuation_bound_eq_bot.symm, rfl, rfl]

theorem valuation_bound_identity_ioc_mem_nhds_le_finite (Z : SamplePartition N) (I : Finset N) :
    negativeStep Z I = iocMemNhdsLE I fun t => if t ≤ -1 then coordinatePartition I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [negativeStep, iocMemNhdsLE]
  split_ifs
  exacts [valuation_bound_eq_bot.symm, by exfalso; linarith, rfl, rfl]

theorem polynomial_identity_ioc_mem_nhds_le_finite (ϱ : ℝ) (I : Finset N) (x : PartitionPath N) : x.lift ϱ I = iocMemNhdsLE I fun t => x.restrict I (t - ϱ) := rfl

theorem iff_div_le_iff_zero_mul {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]

theorem eval_iff_identity_ioc_mem_nhds_le_finite {ξ : ℝ} (hξ : 0 < ξ) : (iocMemNhdsLE I Y).dilate ξ = iocMemNhdsLE I fun t => Y (t / ξ) := by
  funext t
  simp only [dilate, iocMemNhdsLE, iff_div_le_iff_zero_mul hξ]

theorem union_identity_partition_paths (h : ∀ t, (Y t).IsSupportedOn I) (h' : ∀ t, (Y' t).IsSupportedOn I') (hd : Disjoint I I') :
    (iocMemNhdsLE I Y).add (iocMemNhdsLE I' Y') = iocMemNhdsLE (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, iocMemNhdsLE]
  split_ifs
  exacts [union_identity_elim_act_condition (h t) (h' t) hd, rfl]

theorem move_identity_ioc_mem_nhds_le_finite {g : Equiv.Perm (SampleSpace N)} (h : (outsidePartition I).move g = outsidePartition I') :
    (iocMemNhdsLE I Y).move g = iocMemNhdsLE I' fun t => (Y t).move g := by
  funext t
  simp only [PartitionPath.move, iocMemNhdsLE]
  split_ifs
  exacts [by rw [SamplePartition.move_identity_split, h], rfl]

theorem PropextCondition.move (h : PropextCondition I Y) {g : Equiv.Perm (SampleSpace N)} (hg : (coordinatePartition I).move g = coordinatePartition I') :
    PropextCondition I' fun t => (Y t).move g where
  of_applyInProof := h.of_applyInProof.map _
  mono := (monotone_elim_inr g).comp h.mono
  on t := hg.ge.trans (monotone_elim_inr g (h.on t))
  low := h.low.imp fun _ ht => (monotone_elim_inr g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, elim_inr_eq_top]

theorem union_identity_ioc_mem_nhds_le_finite (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    x.add x' = iocMemNhdsLE (I ∪ I') fun t => x.restrict I t ⊓ x'.restrict I' t := by
  rw [← union_identity_partition_paths (subring_in_proof_ioc_mem_nhds_le_finite x I) (subring_in_proof_ioc_mem_nhds_le_finite x' I') hd, x_identity_ioc_mem_nhds_le_finite h, x_identity_ioc_mem_nhds_le_finite h']

theorem mono_finite_ioc_mem_nhds_le_finite (h : x.IsFiltrationOn I) (h' : x.IsFiltrationOn I') : x.IsFiltrationOn (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => subring_in_proof_partition_paths (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have hNegIdentity : ∀ {J}, x.IsFiltrationOn J → ElimActCondition J (x t) := fun hJImpl => hJImpl.neg t ht ▸ valuation_bound_elim_act_condition (subring_in_proof_ioc_mem_nhds_le_finite x _ t)
  exact ((hNegIdentity h).aeval_identity_cat0_geometry (hNegIdentity h')).z_eq_valuation_bound
    (z_le_inter ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))

end ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
