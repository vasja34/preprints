-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.RenamingGroup
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.DisjointSdiffLeTopEq
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.IocMemNhdsLEFinite

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

universe u



variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem size_gt_quotient (I : Finset N) (Y : SamplePartition N) :
    partitionEntropy I Y = ContinuousDifferentiableCondition.H fun a : (n : I) → Fin (CoordinateAlphabet.size (n : N)) => Quotient.mk Y (extendByZero I a) :=
  DisjointUnusedSectionVarsTheory.size_gt_quotient I Y
theorem partition_entropy_nonneg (I : Finset N) (Y : SamplePartition N) : 0 ≤ partitionEntropy I Y :=
  (size_gt_quotient I Y).symm ▸ ContinuousDifferentiableCondition.value_nonneg_neg_mul_log_hright _
theorem top_eq_zero_disjoint_sdiff_le_top_eq (I : Finset N) : partitionEntropy I (⊤ : SamplePartition N) = 0 :=
  DisjointUnusedSectionVarsTheory.top_eq_zero_disjoint_sdiff_le_top_eq I
theorem quotient_sound_le (I : Finset N) {Y Y' : SamplePartition N} (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y :=
  DisjointUnusedSectionVarsTheory.quotient_sound_le I h
theorem y_identity_disjoint_sdiff_le_top_eq {I : Finset N} {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') :
    Y = Y' :=
  DisjointUnusedSectionVarsTheory.y_identity_disjoint_sdiff_le_top_eq hY h e
theorem disjoint_sdiff_le_top_eq {I I' : Finset N} (h : I ⊆ I') {Y : SamplePartition N} (hY : Y.IsSupportedOn I) : partitionEntropy I' Y = partitionEntropy I Y :=
  DisjointUnusedSectionVarsTheory.disjoint_sdiff_le_top_eq h hY
theorem union_eq_add_disjoint_sdiff_le_top_eq {I I' : Finset N} (h : Disjoint I I') {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I)
    (hY' : Y'.IsSupportedOn I') : partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' :=
  DisjointUnusedSectionVarsTheory.union_eq_add_disjoint_sdiff_le_top_eq h hY hY'

namespace PartitionPath
variable {I I' : Finset N} {x x' y : PartitionPath N}
theorem IsFiltrationOn.elim_condition_mono_finite (h : x.IsFiltrationOn I) (le : I ⊆ I') : x.IsFiltrationOn I' :=
  ElimCondition.mono_finite h le
theorem IsFiltrationOn.aeval_identity_cat0_geometry (h : x.IsFiltrationOn I) (h' : x.IsFiltrationOn I') : x.IsFiltrationOn (I ∩ I') :=
  DisjointUnusedSectionVarsTheory.mono_finite_ioc_mem_nhds_le_finite h h'
theorem polynomial_ne_num {κ : Type} [Finite κ] (x : κ → PartitionPath N) (h : ∀ i, (x i).IsFinitelySupportedFiltration) : ∃ I, ∀ i, (x i).IsFiltrationOn I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).elim_condition_mono_finite (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
theorem zero_le_one_move {Y : SamplePartition N} (h : Y.IsSupportedOn I) : (F Y).IsFiltrationOn I :=
  DisjointUnusedSectionVarsTheory.dite_eq_left_const_eq_ioc_mem_nhds_le_finite Y I ▸ (DisjointUnusedSectionVarsTheory.valuation_bound_gt_ioc_mem_nhds_le_finite h 0 1 zero_le_one).move_in_proof
theorem submodule_condition_block_copies {Y : SamplePartition N} (h : Y.IsSupportedOn I) : (negativeStep Y I).IsFiltrationOn I :=
  DisjointUnusedSectionVarsTheory.valuation_bound_identity_ioc_mem_nhds_le_finite Y I ▸ (DisjointUnusedSectionVarsTheory.valuation_bound_gt_ioc_mem_nhds_le_finite h (-1) 0 neg_one_lt_zero.le).move_in_proof
theorem aeval_iff_elim_inr : (zero : PartitionPath N).IsFiltrationOn I :=
  zero_le_one_move le_top
theorem ite_eq_left_eval_iff {Y : SamplePartition N} (h : Y.IsSupportedOn I) : (F Y).IsNonnegativeFiltration :=
  ⟨⟨I, zero_le_one_move h⟩, fun _ ht => ite_eq_left ht⟩
theorem IsFiltrationOn.dilate_of_pos (h : x.IsFiltrationOn I) {ξ : ℝ} (hξ : 0 < ξ) : (x.dilate ξ).IsFiltrationOn I := by
  rw [← DisjointUnusedSectionVarsTheory.x_identity_ioc_mem_nhds_le_finite h, DisjointUnusedSectionVarsTheory.eval_iff_identity_ioc_mem_nhds_le_finite hξ]
  exact ((DisjointUnusedSectionVarsTheory.of_apply_valuation_bound h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t * ξ, mul_div_cancel_right₀ t hξ.ne'⟩).move_in_proof
theorem IsFiltrationOn.add (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') : (x.add x').IsFiltrationOn (I ∪ I') :=
  DisjointUnusedSectionVarsTheory.union_identity_ioc_mem_nhds_le_finite h h' hd ▸ ((DisjointUnusedSectionVarsTheory.of_apply_valuation_bound h).degree_of_le_n (DisjointUnusedSectionVarsTheory.of_apply_valuation_bound h')).move_in_proof
theorem IsFiltrationOn.move (h : x.IsFiltrationOn I) {g : Equiv.Perm (SampleSpace N)} (h₁ : (coordinatePartition I).move g = coordinatePartition I')
    (h₂ : (outsidePartition I).move g = outsidePartition I') : (x.move g).IsFiltrationOn I' := by
  rw [← DisjointUnusedSectionVarsTheory.x_identity_ioc_mem_nhds_le_finite h, DisjointUnusedSectionVarsTheory.move_identity_ioc_mem_nhds_le_finite h₂]
  exact ((DisjointUnusedSectionVarsTheory.of_apply_valuation_bound h).move h₁).move_in_proof
theorem IsFinitelySupportedFiltration.move (h : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) : (x.move g).IsFinitelySupportedFiltration :=
  ElimCondition.move_in_proof_partition_paths h hg (hg.imp fun _ => Renaming.fderiv_identity)
theorem IsFiltrationOn.move_eq_x (h : x.IsFiltrationOn I') {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  rw [← DisjointUnusedSectionVarsTheory.x_identity_ioc_mem_nhds_le_finite h, DisjointUnusedSectionVarsTheory.move_identity_ioc_mem_nhds_le_finite (DisjointUnusedSectionVarsTheory.move_identity_elim_act_condition hg hd)]
  congr 1
  exact funext fun t => hg.move_eq_x hd (DisjointUnusedSectionVarsTheory.subring_in_proof_ioc_mem_nhds_le_finite x I' t)
theorem IsFiltrationOn.lift (h : x.IsFiltrationOn I) {ϱ : ℝ} (hLamBoundBound : 0 ≤ ϱ) : (x.lift ϱ I).IsFiltrationOn I :=
  ((DisjointUnusedSectionVarsTheory.of_apply_valuation_bound h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t + ϱ, add_sub_cancel_right t ϱ⟩).move_in_proof
theorem IsFiltrationOn.at_top_lift (h : x.IsFiltrationOn I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).IsNonnegativeFiltration := by
  obtain ⟨t₀, ht₀⟩ := (DisjointUnusedSectionVarsTheory.of_apply_valuation_bound h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (DisjointUnusedSectionVarsTheory.bot_identity_elim_act_condition ?_)⟩
  exact ((DisjointUnusedSectionVarsTheory.of_apply_valuation_bound h).mono (by linarith)).trans ht₀
theorem add_comm' (x x' : PartitionPath N) : x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
theorem aeval_iff_eq_x (x : PartitionPath N) : x.add zero = x := by
  funext t
  simp only [add, ElimCondition.aeval_iff_eq_bot]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
theorem eval_iff_eq_x (x : PartitionPath N) : x.dilate 1 = x :=
  funext fun t => congrArg x (div_one t)
theorem eval_iff_identity (ξ finiteIndexInProof : ℝ) (x : PartitionPath N) : (x.dilate finiteIndexInProof).dilate ξ = x.dilate (ξ * finiteIndexInProof) :=
  funext fun t => congrArg x (div_div t ξ finiteIndexInProof)
theorem aeval_iff_identity_partition_paths {ξ : ℝ} (hξ : 0 < ξ) : (zero : PartitionPath N).dilate ξ = zero := by
  funext t
  simp only [dilate, ElimCondition.aeval_iff_eq_bot, DisjointUnusedSectionVarsTheory.iff_div_le_iff_zero_mul hξ]
theorem add_eq_mul_block_copies {ξ : ℝ} (hξ : 0 < ξ) (x x' : PartitionPath N) : (x.add x').dilate ξ = (x.dilate ξ).add (x'.dilate ξ) := by
  funext t
  simp only [dilate, add, DisjointUnusedSectionVarsTheory.iff_div_le_iff_zero_mul hξ]
theorem eval_iff_eq_move (g : Equiv.Perm (SampleSpace N)) (ξ : ℝ) (x : PartitionPath N) :
    (x.dilate ξ).move g = (x.move g).dilate ξ := rfl
theorem move_add (g : Equiv.Perm (SampleSpace N)) (x x' : PartitionPath N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [SamplePartition.move_identity_renaming_group g _ _, SamplePartition.move_identity_split g _ _]
theorem aeval_iff_identity_value_nonneg (g : Equiv.Perm (SampleSpace N)) : (zero : PartitionPath N).move g = zero := by
  funext t
  simp only [move, ElimCondition.aeval_iff_eq_bot]
  split_ifs
  exacts [DisjointUnusedSectionVarsTheory.elim_inr_eq_bot g, DisjointUnusedSectionVarsTheory.elim_inr_eq_top g]
theorem move_identity_partition_path (g : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [DisjointUnusedSectionVarsTheory.elim_inr_eq_bot g, rfl, DisjointUnusedSectionVarsTheory.elim_inr_eq_top g]
theorem IsFiltrationOn.valuation_eq_zero (h : x.IsFiltrationOn I) : x.lift 0 I = x := by
  simp only [DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite, sub_zero]
  exact DisjointUnusedSectionVarsTheory.x_identity_ioc_mem_nhds_le_finite h
theorem IsFiltrationOn.lift_identity_block_copies (h : x.IsFiltrationOn I) (ϱ realBlockCopies : ℝ) : (x.lift ϱ I).lift realBlockCopies I = x.lift (ϱ + realBlockCopies) I := by
  rw [DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite realBlockCopies, DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite ϱ, DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite, DisjointUnusedSectionVarsTheory.y_identity_ioc_mem_nhds_le_finite fun _ => DisjointUnusedSectionVarsTheory.subring_in_proof_ioc_mem_nhds_le_finite x I _]
  simp only [sub_sub, add_comm realBlockCopies ϱ]
theorem submodule_condition_eq_aeval_iff : (negativeStep ⊤ I).lift 1 I = (zero : PartitionPath N) := by
  rw [zero, DisjointUnusedSectionVarsTheory.dite_eq_left_const_eq_ioc_mem_nhds_le_finite ⊤ I, DisjointUnusedSectionVarsTheory.valuation_bound_identity_ioc_mem_nhds_le_finite, DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite,
    DisjointUnusedSectionVarsTheory.y_identity_ioc_mem_nhds_le_finite (DisjointUnusedSectionVarsTheory.valuation_bound_gt_ioc_mem_nhds_le_finite le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
theorem lift_identity_partition_paths (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') {ϱ : ℝ} (hLamBoundBound : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [DisjointUnusedSectionVarsTheory.union_identity_ioc_mem_nhds_le_finite h h' hd, DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite, DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite, DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite,
    DisjointUnusedSectionVarsTheory.y_identity_ioc_mem_nhds_le_finite ((DisjointUnusedSectionVarsTheory.of_apply_valuation_bound h).degree_of_le_n (DisjointUnusedSectionVarsTheory.of_apply_valuation_bound h')).on,
    DisjointUnusedSectionVarsTheory.union_identity_partition_paths (fun _ => DisjointUnusedSectionVarsTheory.subring_in_proof_ioc_mem_nhds_le_finite x I _) (fun _ => DisjointUnusedSectionVarsTheory.subring_in_proof_ioc_mem_nhds_le_finite x' I' _) hd]
theorem lift_eq_eval_iff {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).dilate ξ = (x.dilate ξ).lift (ξ * ϱ) I := by
  rw [DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite, DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite, DisjointUnusedSectionVarsTheory.eval_iff_identity_ioc_mem_nhds_le_finite hξ]
  simp only [restrict, dilate, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
theorem lift_eq_move {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite, DisjointUnusedSectionVarsTheory.polynomial_identity_ioc_mem_nhds_le_finite, DisjointUnusedSectionVarsTheory.move_identity_ioc_mem_nhds_le_finite hg.valuation_bound_identity.2]
  simp only [restrict, move, SamplePartition.move_identity_renaming_group, hg.valuation_bound_identity.1]

def mprInProof {J : Type} (s : Finset J) (x : J → PartitionPath N) : PartitionPath N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem empty_eq_aeval_iff {J : Type} (x : J → PartitionPath N) : mprInProof ∅ x = zero :=
  funext fun t => by rw [mprInProof, ElimCondition.aeval_iff_eq_bot, Finset.sup_empty, Finset.inf_empty]
theorem insert_identity {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → PartitionPath N) :
    mprInProof (insert j s) x = (x j).add (mprInProof s x) := by
  funext t
  simp only [mprInProof, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
private theorem disjoint_bi_union_block_copies {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
theorem bi_union_in_proof {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).IsFiltrationOn (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (mprInProof s x).IsFiltrationOn (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact empty_eq_aeval_iff x ▸ aeval_iff_elim_inr
  | insert j s hj ih =>
    rw [insert_identity, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (disjoint_bi_union_block_copies hj hd)
private theorem sup_congr_inf_congr_eq {J : Type} {s : Finset J} {x y : J → PartitionPath N} (h : ∀ j ∈ s, x j = y j) :
    mprInProof s x = mprInProof s y := by
  funext t
  rw [mprInProof, mprInProof, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem icc_le_pow {J : Type} (s : Finset J) : mprInProof s (fun _ => (zero : PartitionPath N)) = zero := by
  funext t
  simp only [mprInProof, ElimCondition.aeval_iff_eq_bot]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
private theorem infinite_place_identity_block_copies {J : Type} (s : Finset J) (x : J → PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) :
    mprInProof s (fun j => (x j).dilate ξ) = (mprInProof s x).dilate ξ := by
  funext t
  simp only [mprInProof, dilate, DisjointUnusedSectionVarsTheory.iff_div_le_iff_zero_mul hξ]
private theorem span_identity_block_copies {J : Type} (s : Finset J) (x y : J → PartitionPath N) :
    mprInProof s (fun j => (x j).add (y j)) = (mprInProof s x).add (mprInProof s y) := by
  funext t
  simp only [mprInProof, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
private theorem eval_iff_identity_block_copies (ξ finiteIndexInProof : ℝ) (x : PartitionPath N) : (x.dilate finiteIndexInProof).dilate ξ = (x.dilate ξ).dilate finiteIndexInProof := by
  rw [eval_iff_identity, eval_iff_identity, mul_comm]
private theorem move_identity_block_copies {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (SampleSpace N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → PartitionPath N, (∀ j ∈ s, (x j).IsFiltrationOn (A j)) →
      mprInProof s (fun j => (x j).move (g j)) = (mprInProof s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.ack_membership _, fun x _ => by rw [empty_eq_aeval_iff, empty_eq_aeval_iff, tag_identity_renaming_group]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := disjoint_bi_union_block_copies hj hd
    have hgjImpl := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g', (hgjImpl.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs : ∀ i ∈ s, (x i).IsFiltrationOn (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hrestImpl := (bi_union_in_proof s x A hs hds).move hg'.valuation_bound_identity.1 hg'.valuation_bound_identity.2
    rw [insert_identity, insert_identity, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).move_eq_x hg' hdj.symm, hrestImpl.move_eq_x hgjImpl hdj]

end PartitionPath

structure PlusAevalIffScaleMoveAddData (Q : PartitionPath N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.IsFinitelySupportedFiltration
  zero : Q PartitionPath.zero
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.dilate ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.IsFiltrationOn I → x'.IsFiltrationOn I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → IsRenaming g → Q (x.move g)
theorem le_top_imp_map : PlusAevalIffScaleMoveAddData (PartitionPath.IsNonnegativeFiltration : PartitionPath N → Prop) := by
  refine ⟨And.left, PartitionPath.ite_eq_left_eval_iff (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h => h.dilate_of_pos hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((DisjointUnusedSectionVarsTheory.iff_div_le_iff_zero_mul hξ).2 ht)
  · rw [PartitionPath.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [PartitionPath.move, h.2 t ht, DisjointUnusedSectionVarsTheory.elim_inr_eq_bot]
theorem aeval_iff_imp_map : PlusAevalIffScaleMoveAddData (PartitionPath.IsFinitelySupportedFiltration : PartitionPath N → Prop) :=
  ⟨id, ⟨∅, PartitionPath.aeval_iff_elim_inr⟩, fun h hξ => h.imp fun _ h => h.dilate_of_pos hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩

namespace PartitionPath
variable {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
def listSum (l : List (PartitionPath MixedAlphabetIndex)) : PartitionPath MixedAlphabetIndex := l.foldr PartitionPath.add PartitionPath.zero
theorem of_fn_eq_univ {n : ℕ} (x : Fin n → PartitionPath MixedAlphabetIndex) : listSum (List.ofFn x) = mprInProof Finset.univ x := by
  induction n with
  | zero => exact (empty_eq_aeval_iff x).symm
  | succ n ih =>
    rw [List.ofFn_succ, listSum, List.foldr_cons, ← listSum, ih, Fin.univ_succ]
    funext t
    simp only [mprInProof, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
theorem IsFiltrationOn.mv_polynomial_iff_aeval_arithmetic_action (h : x.IsFiltrationOn I) (c : ℕ) : (x.mv_polynomial_iff_aeval_arithmetic_action c).IsFiltrationOn (I.image (MixedAlphabetIndex.supIdentity c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := move_identity_partition_paths c I
  exact hg x h ▸ h.move h₁ h₂
theorem aeval_iff_identity_zero (c : ℕ) : (zero : PartitionPath MixedAlphabetIndex).mv_polynomial_iff_aeval_arithmetic_action c = zero := by
  obtain ⟨g, -, -, hg⟩ := move_identity_partition_paths c ∅
  rw [hg _ aeval_iff_elim_inr, aeval_iff_identity_value_nonneg]
theorem eval_iff_identity_partition_paths (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath MixedAlphabetIndex) : (x.dilate ξ).mv_polynomial_iff_aeval_arithmetic_action c = (x.mv_polynomial_iff_aeval_arithmetic_action c).dilate ξ := by
  funext t
  simp only [mv_polynomial_iff_aeval_arithmetic_action, dilate, DisjointUnusedSectionVarsTheory.iff_div_le_iff_zero_mul hξ]
theorem subset_union_left_subset_union_right_eq (c : ℕ) {I' : Finset MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    (x.add x').mv_polynomial_iff_aeval_arithmetic_action c = (x.mv_polynomial_iff_aeval_arithmetic_action c).add (x'.mv_polynomial_iff_aeval_arithmetic_action c) := by
  obtain ⟨g, -, -, hg⟩ := move_identity_partition_paths c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.elim_condition_mono_finite Finset.subset_union_left),
    hg _ (h'.elim_condition_mono_finite Finset.subset_union_right), move_add]
end PartitionPath

structure BlockCopies (m : ℕ) where
  I : Fin m → Finset MixedAlphabetIndex
  pairwise_disjoint_blocks : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → renamingGroup MixedAlphabetIndex
  I' : ∀ j, Fin (q j) → Finset MixedAlphabetIndex
  move_coordinatePartition : ∀ j k, SamplePartition.move (g j k).1 (coordinatePartition (I j)) = coordinatePartition (I' j k)
  move_outsidePartition : ∀ j k, SamplePartition.move (g j k).1 (outsidePartition (I j)) = outsidePartition (I' j k)
  pairwise_disjoint_copies : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def BlockCopies.pow {m : ℕ} (c : BlockCopies m) (x : Fin m → PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex :=
  PartitionPath.listSum (List.ofFn fun j =>
    (PartitionPath.listSum (List.ofFn fun k => (x j).move (c.g j k).1)).dilate (1 / √(c.q j)))

namespace BlockCopies
variable {m : ℕ} (c : BlockCopies m) {x : Fin m → PartitionPath MixedAlphabetIndex}
private theorem log_pos_block_copies (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem of_fn_in_proof (h : ∀ j, (x j).IsFiltrationOn (c.I j)) : (c.pow x).IsFinitelySupportedFiltration ∧ (PartitionPath.listSum (List.ofFn x)).IsFinitelySupportedFiltration := by
  simp only [pow, PartitionPath.of_fn_eq_univ]
  refine ⟨⟨_, PartitionPath.bi_union_in_proof _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, PartitionPath.bi_union_in_proof _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.pairwise_disjoint_blocks ne⟩⟩
  · refine (PartitionPath.bi_union_in_proof _ _ _ (fun k _ => (h j).move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)) fun k _ k' _ ne => ?_).dilate_of_pos
      (c.log_pos_block_copies j)
    exact c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
theorem eval_iff_identity_partition_path {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → PartitionPath MixedAlphabetIndex) :
    c.pow (fun j => (x j).dilate ξ) = (c.pow x).dilate ξ ∧
      PartitionPath.listSum (List.ofFn fun j => (x j).dilate ξ) = (PartitionPath.listSum (List.ofFn x)).dilate ξ := by
  simp only [pow, PartitionPath.of_fn_eq_univ, PartitionPath.eval_iff_eq_move, PartitionPath.infinite_place_identity_block_copies _ _ hξ, PartitionPath.eval_iff_identity_block_copies _ ξ, and_self]
theorem aeval_iff_identity_block_copies : c.pow (fun _ => PartitionPath.zero) = PartitionPath.zero ∧
    PartitionPath.listSum (List.ofFn fun _ : Fin m => PartitionPath.zero) = PartitionPath.zero := by
  simp only [pow, PartitionPath.of_fn_eq_univ, PartitionPath.aeval_iff_identity_value_nonneg, PartitionPath.icc_le_pow, PartitionPath.aeval_iff_identity_partition_paths (c.log_pos_block_copies _),
    and_self]
end BlockCopies

structure PosMoveAddData where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace PosMoveAddData
variable (W : PosMoveAddData) {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
def matrixBlockCopies (x : PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex := PartitionPath.mprInProof W.s fun c => (x.mv_polynomial_iff_aeval_arithmetic_action c).dilate (W.w c)
def cardLeMul (I : Finset MixedAlphabetIndex) : Finset MixedAlphabetIndex := W.s.biUnion fun c => I.image (MixedAlphabetIndex.supIdentity c)
private theorem pairwise_disjoint_gt_image (I : Finset MixedAlphabetIndex) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (MixedAlphabetIndex.supIdentity c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (MixedAlphabetIndex.sup_identity_iff e).1.symm
theorem matrix_bi_union (h : x.IsFiltrationOn I) : (W.matrixBlockCopies x).IsFiltrationOn (W.cardLeMul I) :=
  PartitionPath.bi_union_in_proof _ _ _ (fun c hc => (h.mv_polynomial_iff_aeval_arithmetic_action c).dilate_of_pos (W.pos c hc)) (W.pairwise_disjoint_gt_image I)
theorem disjoint_in_proof_block_copies (h : Disjoint I I') : Disjoint (W.cardLeMul I) (W.cardLeMul I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [cardLeMul, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((MixedAlphabetIndex.sup_identity_iff e).2 ▸ hb)
theorem matrix_eq_zero_block_copies : W.matrixBlockCopies PartitionPath.zero = PartitionPath.zero :=
  (PartitionPath.sup_congr_inf_congr_eq fun c hc => by rw [PartitionPath.aeval_iff_identity_zero, PartitionPath.aeval_iff_identity_partition_paths (W.pos c hc)]).trans
    (PartitionPath.icc_le_pow W.s)
theorem matrix_identity_block_copies {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath MixedAlphabetIndex) : W.matrixBlockCopies (x.dilate ξ) = (W.matrixBlockCopies x).dilate ξ :=
  (PartitionPath.sup_congr_inf_congr_eq fun c _ => by rw [PartitionPath.eval_iff_identity_partition_paths c hξ, PartitionPath.eval_iff_identity_block_copies]).trans (PartitionPath.infinite_place_identity_block_copies W.s _ hξ)
theorem matrix_identity_partition_paths (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    W.matrixBlockCopies (x.add x') = (W.matrixBlockCopies x).add (W.matrixBlockCopies x') :=
  (PartitionPath.sup_congr_inf_congr_eq fun c hc => by rw [PartitionPath.subset_union_left_subset_union_right_eq c h h' hd, PartitionPath.add_eq_mul_block_copies (W.pos c hc)]).trans
    (PartitionPath.span_identity_block_copies W.s _ _)
theorem z_mod_identity_type_perm {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : Renaming g I) :
    ∃ g', IsRenaming g' ∧ ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn I → W.matrixBlockCopies (x.move g) = (W.matrixBlockCopies x).move g' := by
  choose r h₁ h₂ hr using fun c => move_identity_partition_paths c I
  obtain ⟨g', hg', hsum⟩ := PartitionPath.move_identity_block_copies W.s _ (W.pairwise_disjoint_gt_image I)
    (fun c => (r c).1 * g * (r c).1⁻¹) fun c _ => DisjointUnusedSectionVarsTheory.renaming_i hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [matrixBlockCopies, matrixBlockCopies, ← hsum _ fun c hc => (hx.mv_polynomial_iff_aeval_arithmetic_action c).dilate_of_pos (W.pos c hc)]
  refine PartitionPath.sup_congr_inf_congr_eq fun c _ => ?_
  rw [PartitionPath.eval_iff_eq_move, hr c _ (hx.move hg.valuation_bound_identity.1 hg.valuation_bound_identity.2), hr c x hx, ← PartitionPath.move_mul,
    ← PartitionPath.move_mul, inv_mul_cancel_right]
end PosMoveAddData

end ArithmeticProofFramework
