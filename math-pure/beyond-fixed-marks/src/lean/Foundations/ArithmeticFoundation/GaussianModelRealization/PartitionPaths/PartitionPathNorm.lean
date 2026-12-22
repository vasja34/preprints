-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.BlockCopies
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ConeAckMembershipNe
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

universe u


variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

namespace PartitionPath
open RenamingLeBotIffTheory
variable {I I' : Finset N} {x x' y : PartitionPath N}
theorem OnCommonChain.symm (h : OnCommonChain I x x') : OnCommonChain I x' x := more_in_proof h
theorem IsFiltrationOn.eval_iff_partition_path_norm (h : x.IsFiltrationOn I) {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    OnCommonChain I (x.dilate ξ) (x.dilate finiteIndexInProof) :=
  ⟨h.dilate_of_pos hξ, h.dilate_of_pos hAevalIffEval, fun _ _ => (le_total_imp h).2.2 _ _⟩
theorem IsFiltrationOn.aeval_iff_partition_path_norm (h : x.IsFiltrationOn I) : OnCommonChain I x zero :=
  ⟨h, aeval_iff_elim_inr, fun s t => aeval_iff_eq_valuation_bound (I := I) t ▸ y_le_valuation_bound (subring_in_proof_ioc_mem_nhds_le_finite x I s) _⟩
theorem OnCommonChain.lift' (h : OnCommonChain I x x') {ϱ realBlockCopies : ℝ} (hLamBoundBound : 0 ≤ ϱ) (hValueNonnegGetIntegral : 0 ≤ realBlockCopies) :
    OnCommonChain I (x.lift ϱ I) (x'.lift realBlockCopies I) :=
  ⟨h.1.lift hLamBoundBound, h.2.1.lift hValueNonnegGetIntegral, fun s t => by rw [lift_eq_sub, lift_eq_sub]; exact h.2.2 _ _⟩
theorem IsFiltrationOn.lift_valuation_bound (h : x.IsFiltrationOn I) {ϱ realBlockCopies : ℝ} (hLamBoundBound : 0 ≤ ϱ) (hValueNonnegGetIntegral : 0 ≤ realBlockCopies) :
    OnCommonChain I (x.lift ϱ I) (x.lift realBlockCopies I) ∧ OnCommonChain I (x.lift ϱ I) (F (coordinatePartition I)) ∧
      OnCommonChain I x (negativeStep ⊤ I) :=
  ⟨(le_total_imp h).lift' hLamBoundBound hValueNonnegGetIntegral,
    ⟨h.lift hLamBoundBound, zero_le_one_move le_rfl, fun s t => valuation_bound_identity_coordinate_partition (I := I) t ▸ y_le_valuation_bound (subring_in_proof_ioc_mem_nhds_le_finite _ I s) _⟩,
    ⟨h, submodule_condition_block_copies le_top, fun s t => submodule_condition_eq_valuation_bound (I := I) t ▸ y_le_valuation_bound (subring_in_proof_ioc_mem_nhds_le_finite x I s) _⟩⟩
theorem OnCommonChain.lift (h : OnCommonChain I x x') {ϱ : ℝ} (hLamBoundBound : 0 ≤ ϱ) :
    OnCommonChain I (x.lift ϱ I) (x'.lift ϱ I) ∧ entropyProfileDist I (x.lift ϱ I) (x'.lift ϱ I) = entropyProfileDist I x x' := by
  refine ⟨h.lift' hLamBoundBound hLamBoundBound, congrArg Real.sqrt (RenamingLeBotIffTheory.valuation_bound_identity_cone_ack_membership_ne fun r hr => ?_)⟩
  rw [lift_eq_add h.1 ϱ hr, lift_eq_add h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem valuation_bound_identity_finite_index_in_proof (x x' : PartitionPath N) {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    entropyProfilePairing I (x.dilate ξ) (x'.dilate finiteIndexInProof) = ξ * finiteIndexInProof * entropyProfilePairing I x x' := by
  simp only [entropyProfilePairing, eval_iff_eq_mul_cone_ack_membership_ne _ hξ, eval_iff_eq_mul_cone_ack_membership_ne _ hAevalIffEval, mul_mul_mul_comm ξ _ finiteIndexInProof,
    intervalIntegral.integral_const_mul]
theorem OnCommonChain.eval_iff (h : OnCommonChain I x x') {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    OnCommonChain I (x.dilate ξ) (x'.dilate finiteIndexInProof) ∧ entropyProfilePairing I (x.dilate ξ) (x'.dilate finiteIndexInProof) = ξ * finiteIndexInProof * entropyProfilePairing I x x' :=
  ⟨⟨h.1.dilate_of_pos hξ, h.2.1.dilate_of_pos hAevalIffEval, fun _ _ => h.2.2 _ _⟩, valuation_bound_identity_finite_index_in_proof x x' hξ hAevalIffEval⟩
theorem entropy_pairing_of_le {Y Y' : SamplePartition N} (h : Y.IsSupportedOn I) (le : Y ≤ Y') :
    OnCommonChain I (F Y) (F Y') ∧ entropyProfilePairing I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.IsSupportedOn I := h.trans le
  refine ⟨⟨zero_le_one_move h, zero_le_one_move h', fun s t => ?_⟩, subring_ioc_eq h le⟩
  rw [valuation_bound_identity_y_le_valuation_bound h, valuation_bound_identity_y_le_valuation_bound h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem valuation_bound_identity_on_common_chain (h : OnCommonChain I x x') (h' : OnCommonChain I' x x') : entropyProfilePairing I x x' = entropyProfilePairing I' x x' :=
  (union_sdiff_of_subset_union_identity_eq (h.1.aeval_identity_cat0_geometry h'.1) (h.2.1.aeval_identity_cat0_geometry h'.2.1) Finset.inter_subset_left h).trans
    (union_sdiff_of_subset_union_identity_eq (h.1.aeval_identity_cat0_geometry h'.1) (h.2.1.aeval_identity_cat0_geometry h'.2.1) Finset.inter_subset_right h').symm
theorem valuation_bound_identity_ideal_ind_rename_bind_data (I : Finset N) (x x' : PartitionPath N) : entropyProfilePairing I x x' = entropyProfilePairing I x' x := by
  simp only [entropyProfilePairing, mul_comm]
theorem valuation_bound_identity_partition_path (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    entropyProfileDist I x x' ^ 2 = entropyProfilePairing I x x + entropyProfilePairing I x' x' - 2 * entropyProfilePairing I x x' := by
  have := (valuation_bound_cone_ack_membership_ne h).s_sup_identity (valuation_bound_cone_ack_membership_ne h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [entropyProfileDist, Real.sq_sqrt (intervalIntegral.integral_nonneg (partition_entropy_nonneg _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem entropy_pairing_sq_le (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    entropyProfilePairing I x x' ^ 2 ≤ entropyProfilePairing I x x * entropyProfilePairing I x' x' := (valuation_bound_cone_ack_membership_ne h).s_sup_bound_pf_pe (valuation_bound_cone_ack_membership_ne h')

theorem valuation_bound_identity_partition_path_norm (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) {ϱ : ℝ} (hLamBoundBound : 0 ≤ ϱ) :
    entropyProfilePairing I (x.lift ϱ I) x' = ϱ * entropyProfilePairing I (F (coordinatePartition I)) x' + entropyProfilePairing I x x' := by
  have top := ((valuation_bound_cone_ack_membership_ne (zero_le_one_move (I := I) le_rfl)).interval_integrable_gt_s_sup (valuation_bound_cone_ack_membership_ne h')).const_mul ϱ
  have pair := (valuation_bound_cone_ack_membership_ne h).interval_integrable_gt_s_sup (valuation_bound_cone_ack_membership_ne h')
  simp only [← s_sup_identity_cone_ack_membership_ne] at top pair
  rw [entropyProfilePairing, entropyProfilePairing, entropyProfilePairing, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine RenamingLeBotIffTheory.valuation_bound_identity_cone_ack_membership_ne fun r hr => ?_
  rw [lift_eq_add h ϱ hr, a_identity_cone_ack_membership_ne valuation_bound_identity_coordinate_partition hr, one_mul, add_mul]

theorem valuation_bound_identity_partition_paths (h : x.IsFiltrationOn I) : entropyProfilePairing I (negativeStep ⊤ I) x = -entropyProfilePairing I (F (coordinatePartition I)) x := by
  rw [entropyProfilePairing, entropyProfilePairing, ← intervalIntegral.integral_neg]
  refine RenamingLeBotIffTheory.valuation_bound_identity_cone_ack_membership_ne fun r hr => ?_
  rw [a_identity_cone_ack_membership_ne submodule_condition_eq_valuation_bound hr, a_identity_cone_ack_membership_ne valuation_bound_identity_coordinate_partition hr, neg_mul]

open Classical in
def norm (x : PartitionPath N) : ℝ := if h : x.IsFinitelySupportedFiltration then √(entropyProfilePairing h.choose x x) else 0
theorem norm_nonneg_partition_path_norm (x : PartitionPath N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem IsFiltrationOn.norm_eq_valuation_bound (h : x.IsFiltrationOn I) : x.norm ^ 2 = entropyProfilePairing I x x := by
  have plus : x.IsFinitelySupportedFiltration := ⟨I, h⟩
  rw [norm, dite_eq_left plus, valuation_bound_identity_on_common_chain (le_total_imp plus.choose_spec) (le_total_imp h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (partition_entropy_nonneg _ _) fun _ _ => mul_self_nonneg _
theorem aeval_iff_eq_zero : (zero : PartitionPath N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((aeval_iff_elim_inr (I := ∅)).norm_eq_valuation_bound.trans (aeval_iff_eq_zero_cone_ack_membership_ne _))
theorem IsFinitelySupportedFiltration.norm_eq_zero_iff (h : x.IsFinitelySupportedFiltration) : x.norm = 0 ↔ x = zero := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => x_eq_aeval_iff h (by rw [← h.norm_eq_valuation_bound, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ aeval_iff_eq_zero⟩
theorem IsFinitelySupportedFiltration.eval_iff_eq_norm (h : x.IsFinitelySupportedFiltration) {ξ : ℝ} (hξ : 0 < ξ) : (x.dilate ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (norm_nonneg_partition_path_norm _) (mul_nonneg hξ.le (norm_nonneg_partition_path_norm _)) two_ne_zero, (h.dilate_of_pos hξ).norm_eq_valuation_bound,
    valuation_bound_identity_finite_index_in_proof x x hξ hξ, mul_pow, h.norm_eq_valuation_bound, sq]
theorem IsFinitelySupportedFiltration.move_eq_norm (h : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.IsFiltrationOn (I ∪ J) := h.elim_condition_mono_finite Finset.subset_union_left
  have supportEqAlgebraMap : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (norm_nonneg_partition_path_norm _) (norm_nonneg_partition_path_norm _) two_ne_zero, on.norm_eq_valuation_bound,
    (on.move supportEqAlgebraMap.valuation_bound_identity.1 supportEqAlgebraMap.valuation_bound_identity.2).norm_eq_valuation_bound, entropyProfilePairing, entropyProfilePairing, move_identity_cone_ack_membership_ne supportEqAlgebraMap]
theorem norm_identity_partition_path_norm (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_eq_valuation_bound, h.norm_eq_valuation_bound, h'.norm_eq_valuation_bound, union_eq_add_cone_ack_membership_ne h h' hd]
theorem IsFiltrationOn.valuation_bound_eq_norm_partition_path_norm (h : x.IsFiltrationOn I) {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    entropyProfileDist I (x.dilate ξ) (x.dilate finiteIndexInProof) = |ξ - finiteIndexInProof| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ entropyProfileDist I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg_partition_path_norm _))
    two_ne_zero, valuation_bound_identity_partition_path (h.dilate_of_pos hξ) (h.dilate_of_pos hAevalIffEval), valuation_bound_identity_finite_index_in_proof x x hξ hξ, valuation_bound_identity_finite_index_in_proof x x hAevalIffEval hAevalIffEval,
    valuation_bound_identity_finite_index_in_proof x x hξ hAevalIffEval, mul_pow, sq_abs, h.norm_eq_valuation_bound]
  ring
theorem IsFiltrationOn.valuation_bound_eq_norm (h : x.IsFiltrationOn I) : entropyProfileDist I x zero = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ entropyProfileDist I _ _ from Real.sqrt_nonneg _) (norm_nonneg_partition_path_norm _) two_ne_zero,
    valuation_bound_identity_partition_path h aeval_iff_elim_inr, aeval_iff_eq_zero_cone_ack_membership_ne, aeval_iff_eq_zero_cone_ack_membership_ne, h.norm_eq_valuation_bound]
  ring

theorem norm_identity_partition_paths {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).IsFiltrationOn (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (mprInProof s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [empty_eq_aeval_iff, aeval_iff_eq_zero, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).IsFiltrationOn (A k) := fun k hk => h k (sub hk)
    have disjointSpan : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [insert_identity, norm_identity_partition_path_norm (h j (Finset.mem_insert_self j s)) (bi_union_in_proof s x A on (hd.subset sub)) disjointSpan,
      ih on (hd.subset sub), Finset.sum_insert hj]
end PartitionPath

open PartitionPath in
theorem BlockCopies.norm_eq_of_fn {m : ℕ} (c : BlockCopies m) {x : Fin m → PartitionPath MixedAlphabetIndex}
    (h : ∀ j, (x j).IsFiltrationOn (c.I j)) :
    (c.pow x).norm = (PartitionPath.listSum (List.ofFn x)).norm := by
  have matrixTaggedFunctionalRealization : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.pairwise_disjoint_copies ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => matrixTaggedFunctionalRealization k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).IsFiltrationOn (c.I' j k) := fun j k => (h j).move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)
  have block : ∀ j, (mprInProof Finset.univ fun k => (x j).move (c.g j k).1).IsFiltrationOn (Finset.univ.biUnion (c.I' j)) :=
    fun j => bi_union_in_proof _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have hValuePosPartitionPathNorm : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have dualNumberDualNumberFilterCondition : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => matrixTaggedFunctionalRealization k k' fun e => ne (congrArg Sigma.fst e)
  simp only [BlockCopies.pow, of_fn_eq_univ]
  rw [← pow_left_inj₀ (PartitionPath.norm_nonneg_partition_path_norm _) (PartitionPath.norm_nonneg_partition_path_norm _) two_ne_zero,
    norm_identity_partition_paths _ _ _ (fun j _ => (block j).dilate_of_pos (hValuePosPartitionPathNorm j)) dualNumberDualNumberFilterCondition,
    norm_identity_partition_paths _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.pairwise_disjoint_blocks ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsFinitelySupportedFiltration.eval_iff_eq_norm ⟨_, block j⟩ (hValuePosPartitionPathNorm j), mul_pow, norm_identity_partition_paths _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => IsFinitelySupportedFiltration.move_eq_norm ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open PartitionPath in
theorem PosMoveAddData.matrix_eq_norm (W : PosMoveAddData) {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : (W.matrixBlockCopies x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.mv_polynomial_iff_aeval_arithmetic_action c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := move_identity_partition_paths c I
    rw [hg x h, IsFinitelySupportedFiltration.move_eq_norm ⟨I, h⟩ g.2]
  have matrixTaggedFunctionalRealization : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (MixedAlphabetIndex.supIdentity c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (MixedAlphabetIndex.sup_identity_iff e).1.symm
  rw [← pow_left_inj₀ (PartitionPath.norm_nonneg_partition_path_norm _) (PartitionPath.norm_nonneg_partition_path_norm _) two_ne_zero, PosMoveAddData.matrixBlockCopies,
    norm_identity_partition_paths _ _ _ (fun c hc => (h.mv_polynomial_iff_aeval_arithmetic_action c).dilate_of_pos (W.pos c hc)) matrixTaggedFunctionalRealization,
    Finset.sum_congr rfl fun c hc => by rw [IsFinitelySupportedFiltration.eval_iff_eq_norm ⟨_, h.mv_polynomial_iff_aeval_arithmetic_action c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end ArithmeticProofFramework
