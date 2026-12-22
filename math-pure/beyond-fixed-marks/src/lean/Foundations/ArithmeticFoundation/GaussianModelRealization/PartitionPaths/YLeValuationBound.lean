-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.BlockCopies
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.RenamingLeBotIffTheory
open ElimCondition PartitionPath

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' D : Finset N} {x x' : PartitionPath N} {Y Y' Z : SamplePartition N}

private def normLeBoundedContinuousFunction (I : Finset N) (a b : SampleSpace N) : SampleSpace N := fun n => if n ∈ I then b n else a n

private theorem valuation_bound_partition_paths (a b : SampleSpace N) : coordinatePartition I (normLeBoundedContinuousFunction I a b) b := valuation_bound_iff.2 fun _ hn => ite_eq_left hn
private theorem ite_eq_right_y_le_valuation_bound (a b : SampleSpace N) : outsidePartition I a (normLeBoundedContinuousFunction I a b) := iff_elim_condition.2 fun _ hn => (ite_eq_right hn).symm

theorem valuation_bound_bound_elim_act_condition (hd : Disjoint I D) : outsidePartition I ≤ coordinatePartition D :=
  fun _ _ e => valuation_bound_iff.2 fun n hn => iff_elim_condition.1 e n (Finset.disjoint_right.1 hd hn)

theorem valuation_bound_eq_bot : coordinatePartition I ⊓ outsidePartition I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [valuation_bound_iff.1 e.1 n hn, iff_elim_condition.1 e.2 n hn]

theorem valuation_bound_eq_y (h : Y.IsSupportedOn I) : Y ⊓ outsidePartition I ⊔ coordinatePartition I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ outsidePartition I) a (normLeBoundedContinuousFunction I a b) := ⟨Y.trans e (Y.symm (h (valuation_bound_partition_paths a b))), ite_eq_right_y_le_valuation_bound a b⟩
  exact (Y ⊓ outsidePartition I ⊔ coordinatePartition I).trans (le_sup_left (a := Y ⊓ outsidePartition I) h₁) (le_sup_right (b := coordinatePartition I) (valuation_bound_partition_paths a b))

theorem y_le_z (hY : Y.IsSupportedOn I) (hZImpl : Z.IsSupportedOn I) (hd : Disjoint I D) (h : Y ⊓ coordinatePartition D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (valuation_bound_partition_paths a b))), valuation_bound_bound_elim_act_condition hd (ite_eq_right_y_le_valuation_bound a b)⟩) (hZImpl (valuation_bound_partition_paths a b))

theorem subring_in_proof_ioc_mem_nhds_le_finite (x : PartitionPath N) (I : Finset N) (t : ℝ) : (x.restrict I t).IsSupportedOn I := le_sup_right

theorem monotone_in_proof_y_le_valuation_bound (h : x.IsFiltrationOn I) : Monotone (x.restrict I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem sup_eq_left_pos_eq (h : x.IsFiltrationOn I) {t : ℝ} (ht : 0 < t) : x.restrict I t = x t := sup_eq_left.2 (h.pos t ht)

theorem lift_eq_sub (ϱ t : ℝ) : (x.lift ϱ I).restrict I t = x.restrict I (t - ϱ) := by
  rw [PartitionPath.restrict, PartitionPath.lift]
  split_ifs
  exacts [valuation_bound_eq_y (subring_in_proof_ioc_mem_nhds_le_finite x I _), sup_eq_left.2 (subring_in_proof_ioc_mem_nhds_le_finite x I _)]

theorem valuation_bound_identity_y_le_valuation_bound (h : Y.IsSupportedOn I) (t : ℝ) : (F Y).restrict I t = if t ≤ 0 then coordinatePartition I else if t ≤ 1 then Y else ⊤ := by
  rw [PartitionPath.restrict, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem aeval_iff_eq_valuation_bound (t : ℝ) : (zero : PartitionPath N).restrict I t = if t ≤ 0 then coordinatePartition I else ⊤ := by
  rw [zero, valuation_bound_identity_y_le_valuation_bound le_top, ite_self]

theorem valuation_bound_identity_coordinate_partition (t : ℝ) : (F (coordinatePartition I)).restrict I t = if t ≤ 1 then coordinatePartition I else ⊤ := by
  rw [valuation_bound_identity_y_le_valuation_bound le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem submodule_condition_eq_valuation_bound (t : ℝ) : (negativeStep ⊤ I).restrict I t = if t ≤ -1 then coordinatePartition I else ⊤ := by
  rw [PartitionPath.restrict, negativeStep]
  split_ifs
  exacts [bot_sup_eq _, valuation_bound_eq_y le_top, top_sup_eq _]

theorem move_identity_y_le_valuation_bound {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).restrict I t = (x.restrict I t).move g := by
  rw [PartitionPath.restrict, PartitionPath.restrict, SamplePartition.move_identity_renaming_group, hg.valuation_bound_identity.1]
  rfl

theorem union_identity_y_le_valuation_bound (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').restrict (I ∪ I') t = x.restrict I t ⊓ x'.restrict I' t := by
  have le : coordinatePartition (I ∪ I') ≤ x.restrict I t ⊓ x'.restrict I' t :=
    le_inf ((valuation_bound_bound Finset.subset_union_left).trans (subring_in_proof_ioc_mem_nhds_le_finite x I t))
      ((valuation_bound_bound Finset.subset_union_right).trans (subring_in_proof_ioc_mem_nhds_le_finite x' I' t))
  rw [PartitionPath.restrict, PartitionPath.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((valuation_bound_bound_elim_act_condition hd).trans (subring_in_proof_ioc_mem_nhds_le_finite x' I' t))
    · exact inf_le_right.trans ((valuation_bound_bound_elim_act_condition hd.symm).trans (subring_in_proof_ioc_mem_nhds_le_finite x I t))
    ·
      have h₁ : (x.restrict I t ⊓ outsidePartition I) a (normLeBoundedContinuousFunction I a b) :=
        ⟨(x.restrict I t).trans e.1 ((x.restrict I t).symm (subring_in_proof_ioc_mem_nhds_le_finite x I t (valuation_bound_partition_paths a b))), ite_eq_right_y_le_valuation_bound a b⟩
      have h₂ : (x'.restrict I' t ⊓ outsidePartition I') (normLeBoundedContinuousFunction I a b) (normLeBoundedContinuousFunction I' (normLeBoundedContinuousFunction I a b) b) :=
        ⟨(x'.restrict I' t).trans ((x'.restrict I' t).symm (subring_in_proof_ioc_mem_nhds_le_finite x' I' t (valuation_bound_bound_elim_act_condition hd (ite_eq_right_y_le_valuation_bound a b))))
          ((x'.restrict I' t).trans e.2 ((x'.restrict I' t).symm (subring_in_proof_ioc_mem_nhds_le_finite x' I' t (valuation_bound_partition_paths _ b)))), ite_eq_right_y_le_valuation_bound _ b⟩
      have h₃ : coordinatePartition (I ∪ I') (normLeBoundedContinuousFunction I' (normLeBoundedContinuousFunction I a b) b) b := valuation_bound_iff.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [normLeBoundedContinuousFunction, hn]
      exact Setoid.trans' _ (le_sup_left (b := coordinatePartition (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.restrict I' t ⊓ outsidePartition I') h₁) (le_sup_right (a := x.restrict I t ⊓ outsidePartition I) h₂)))
        (le_sup_right (b := coordinatePartition (I ∪ I')) h₃)
  · rw [← sup_eq_left_pos_eq h (not_le.1 ht), ← sup_eq_left_pos_eq h' (not_le.1 ht), sup_eq_left.2 le]

theorem union_eq_aeval_iff (h : x.IsFiltrationOn I) (hd : Disjoint I D) (t : ℝ) :
    x.restrict (I ∪ D) t = x.restrict I t ⊓ (zero : PartitionPath N).restrict D t := by
  rw [← union_identity_y_le_valuation_bound h PartitionPath.aeval_iff_elim_inr hd, aeval_iff_eq_x]

theorem y_le_valuation_bound (hY : Y.IsSupportedOn I) (p : Prop) [Decidable p] :
    Y ≤ (if p then coordinatePartition I else ⊤) ∨ (if p then coordinatePartition I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end ArithmeticProofFramework.RenamingLeBotIffTheory
