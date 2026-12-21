-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PfPe
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.YLeValuationBound

@[expose] public section

open Set
noncomputable section
namespace ArithmeticProofFramework.RenamingLeBotIffTheory
open PartitionPath

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : PartitionPath N} {Y Y' : SamplePartition N}

def coneAckMembershipNe (I : Finset N) (x : PartitionPath N) (t : ℝ) : ℝ := partitionEntropy I (x.restrict I t)

theorem s_sup_identity_cone_ack_membership_ne (x : PartitionPath N) (I : Finset N) : x.entropyQuantile I = sSupPfPe (coneAckMembershipNe I x) := rfl

theorem valuation_bound_cone_ack_membership_ne (h : x.IsFiltrationOn I) : AntiAntitoneIocPfData (partitionEntropy I (coordinatePartition I)) (coneAckMembershipNe I x) where
  anti _ _ st := quotient_sound_le I (monotone_in_proof_y_le_valuation_bound h st)
  left t := (h.left t).imp fun _ is_open_mem_target => ⟨is_open_mem_target.1, fun s hs => by rw [coneAckMembershipNe, coneAckMembershipNe, PartitionPath.restrict, is_open_mem_target.2 s hs, PartitionPath.restrict]⟩
  low := h.low.imp fun a ha t ht => by
    rw [coneAckMembershipNe, PartitionPath.restrict, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [coneAckMembershipNe, PartitionPath.restrict, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, top_eq_zero_disjoint_sdiff_le_top_eq]

theorem valuation_bound_identity_cone_ack_membership_ne {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I)), u r = v r) :
    ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), u r = ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (partition_entropy_nonneg _ _)] at hr))

section CoeffCondition
variable {r : ℝ}

theorem eval_iff_eq_mul_cone_ack_membership_ne (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.dilate ξ).entropyQuantile I r = ξ * x.entropyQuantile I r := by
  rw [PartitionPath.entropyQuantile, PartitionPath.entropyQuantile, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem lift_eq_add (h : x.IsFiltrationOn I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) :
    (x.lift ϱ I).entropyQuantile I r = ϱ + x.entropyQuantile I r :=
  s_sup_eq_a (e := coneAckMembershipNe I (x.lift ϱ I)) fun t => by
    rw [coneAckMembershipNe, lift_eq_sub, ← sub_le_iff_le_add', s_sup_identity_cone_ack_membership_ne, (valuation_bound_cone_ack_membership_ne h).s_sup_iff hr, coneAckMembershipNe]

theorem a_identity_cone_ack_membership_ne {a : ℝ} (h : ∀ t, x.restrict I t = if t ≤ a then coordinatePartition I else ⊤)
    (hr : r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) : x.entropyQuantile I r = a :=
  s_sup_eq_a (e := coneAckMembershipNe I x) fun t => by
    rw [coneAckMembershipNe, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [top_eq_zero_disjoint_sdiff_le_top_eq]; exact hr.1.not_ge) ht

theorem iff_of_true_zero_le_one_le (h : Y.IsSupportedOn I) (hr : r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) :
    (F Y).entropyQuantile I r = if r ≤ partitionEntropy I Y then 1 else 0 :=
  s_sup_eq_a (e := coneAckMembershipNe I (F Y)) fun t => by
    rw [coneAckMembershipNe, valuation_bound_identity_y_le_valuation_bound h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [top_eq_zero_disjoint_sdiff_le_top_eq]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [top_eq_zero_disjoint_sdiff_le_top_eq]; exact hr.1.not_ge) ‹_›

theorem move_identity_cone_ack_membership_ne {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) : (x.move g).entropyQuantile I = x.entropyQuantile I := by
  funext r
  simp only [PartitionPath.entropyQuantile, move_identity_y_le_valuation_bound hg, (hg.move_identity_restrict (subring_in_proof_ioc_mem_nhds_le_finite x I _)).2]

end CoeffCondition

theorem aeval_iff_eq_zero_cone_ack_membership_ne (x : PartitionPath N) : entropyProfilePairing I x PartitionPath.zero = 0 := by
  rw [entropyProfilePairing, valuation_bound_identity_cone_ack_membership_ne (v := fun _ => 0) fun r hr => by rw [a_identity_cone_ack_membership_ne aeval_iff_eq_valuation_bound hr, mul_zero],
    intervalIntegral.integral_zero]

theorem subring_ioc_eq (h : Y.IsSupportedOn I) (le : Y ≤ Y') : entropyProfilePairing I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.IsSupportedOn I := h.trans le
  have val : ∀ r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I)), (F Y).entropyQuantile I r * (F Y').entropyQuantile I r =
      indicator {r | r ≤ partitionEntropy I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [iff_of_true_zero_le_one_le h hr, iff_of_true_zero_le_one_le h' hr, indicator_apply]
    by_cases hr' : r ≤ partitionEntropy I Y'
    · simp [hr', hr'.trans (quotient_sound_le I le)]
    · simp [hr']
  rw [entropyProfilePairing, valuation_bound_identity_cone_ack_membership_ne val, intervalIntegral.integral_indicator ⟨partition_entropy_nonneg _ _, quotient_sound_le I h'⟩]
  simp

theorem union_eq_add_partition_paths (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') (t : ℝ) :
    coneAckMembershipNe (I ∪ I') (x.add x') t = coneAckMembershipNe I x t + coneAckMembershipNe I' x' t := by
  rw [coneAckMembershipNe, union_identity_y_le_valuation_bound h h' hd, union_eq_add_disjoint_sdiff_le_top_eq hd (subring_in_proof_ioc_mem_nhds_le_finite _ _ _) (subring_in_proof_ioc_mem_nhds_le_finite _ _ _), coneAckMembershipNe, coneAckMembershipNe]

theorem union_eq_add_cone_ack_membership_ne (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    entropyProfilePairing (I ∪ I') (x.add x') (x.add x') = entropyProfilePairing I x x + entropyProfilePairing I' x' x' :=
  (valuation_bound_cone_ack_membership_ne h).s_sup_identity_partition_paths (valuation_bound_cone_ack_membership_ne h') (valuation_bound_cone_ack_membership_ne (h.add h' hd)) (union_eq_add_partition_paths h h' hd)

theorem ite_eq_left_ite_eq_right_le (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (hd : Disjoint I D) (hc : OnCommonChain (I ∪ D) x x')
    (hD : partitionEntropy D (coordinatePartition D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.restrict I s ≤ x'.restrict I t := by
  have comp := hc.2.2 s t
  rw [union_eq_aeval_iff h hd, union_eq_aeval_iff h' hd, aeval_iff_eq_valuation_bound, aeval_iff_eq_valuation_bound, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact y_le_z (subring_in_proof_ioc_mem_nhds_le_finite _ _ _) (subring_in_proof_ioc_mem_nhds_le_finite _ _ _) hd le
  · have top : ⊤ ≤ coordinatePartition D := y_le_z le_top le_rfl hd.symm
      (inf_le_right.trans ((subring_in_proof_ioc_mem_nhds_le_finite x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, top_eq_zero_disjoint_sdiff_le_top_eq]) hD

theorem more_in_proof (h : OnCommonChain I x x') : OnCommonChain I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem union_identity_cone_ack_membership_ne (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (hd : Disjoint I D) (hc : OnCommonChain (I ∪ D) x x') :
    entropyProfilePairing (I ∪ D) x x' = entropyProfilePairing I x x' := by
  have hAevalIffIdentityConeAckMembershipNe : (PartitionPath.zero : PartitionPath N).IsFiltrationOn D := aeval_iff_elim_inr
  have more : ∀ {y : PartitionPath N}, y.IsFiltrationOn I → ∀ t, coneAckMembershipNe (I ∪ D) y t = coneAckMembershipNe I y t + coneAckMembershipNe D PartitionPath.zero t := fun hy t => by
    rw [← union_eq_add_partition_paths hy hAevalIffIdentityConeAckMembershipNe hd, aeval_iff_eq_x]
  have drop : ∀ t, coneAckMembershipNe D (PartitionPath.zero : PartitionPath N) t = if t ≤ 0 then partitionEntropy D (coordinatePartition D) else 0 := fun t => by
    rw [coneAckMembershipNe, aeval_iff_eq_valuation_bound, apply_ite (partitionEntropy D), top_eq_zero_disjoint_sdiff_le_top_eq]
  rw [← add_zero (entropyProfilePairing I x x'), ← aeval_iff_eq_zero_cone_ack_membership_ne (I := D) PartitionPath.zero]
  refine (AntiAntitoneIocPfData.s_sup_identity_pf_pe (valuation_bound_cone_ack_membership_ne h) (valuation_bound_cone_ack_membership_ne h') (valuation_bound_cone_ack_membership_ne hAevalIffIdentityConeAckMembershipNe) (valuation_bound_cone_ack_membership_ne hAevalIffIdentityConeAckMembershipNe) (valuation_bound_cone_ack_membership_ne hc.1)
    (valuation_bound_cone_ack_membership_ne hc.2.1) fun s t => ?_ :)
  have pos := partition_entropy_nonneg D (coordinatePartition D)
  rw [more h, more h', drop, drop]
  by_cases hD : partitionEntropy D (coordinatePartition D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : coneAckMembershipNe I x' t ≤ coneAckMembershipNe I x s := quotient_sound_le I (ite_eq_left_ite_eq_right_le h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : coneAckMembershipNe I x s ≤ coneAckMembershipNe I x' t := quotient_sound_le I (ite_eq_left_ite_eq_right_le h' h hd (more_in_proof hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem union_sdiff_of_subset_union_identity_eq (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (le : I ⊆ I') (hc : OnCommonChain I' x x') :
    entropyProfilePairing I' x x' = entropyProfilePairing I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact union_identity_cone_ack_membership_ne h h' Finset.disjoint_sdiff hc

theorem le_total_imp (h : x.IsFiltrationOn I) : OnCommonChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => monotone_in_proof_y_le_valuation_bound h st) fun existsSubalgebraIsAlgebraic => monotone_in_proof_y_le_valuation_bound h existsSubalgebraIsAlgebraic⟩

theorem x_eq_aeval_iff (h : x.IsFiltrationOn I) (h₀ : entropyProfilePairing I x x = 0) : x = PartitionPath.zero := by
  obtain ⟨above, below⟩ := (valuation_bound_cone_ack_membership_ne h).interval_integral_integral_of_le_le h₀
  funext t
  rw [ElimCondition.aeval_iff_eq_bot]
  split_ifs with ht
  · rw [h.neg t ht, ← y_identity_disjoint_sdiff_le_top_eq (Y := coordinatePartition I) le_rfl (subring_in_proof_ioc_mem_nhds_le_finite x I t) (below t ht).ge, valuation_bound_eq_bot]
  · rw [← sup_eq_left_pos_eq h (not_le.1 ht)]
    exact y_identity_disjoint_sdiff_le_top_eq (subring_in_proof_ioc_mem_nhds_le_finite x I t) le_top ((above t (not_le.1 ht)).trans (top_eq_zero_disjoint_sdiff_le_top_eq I).symm).le

end ArithmeticProofFramework.RenamingLeBotIffTheory
