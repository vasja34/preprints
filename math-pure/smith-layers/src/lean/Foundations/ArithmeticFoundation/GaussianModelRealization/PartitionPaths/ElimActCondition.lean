-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.RenamingGroup
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ElimCondition

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : SamplePartition N}

def normLeBoundedContinuousFunction (I : Finset N) (a b : SampleSpace N) : SampleSpace N := fun n => if n ∈ I then b n else a n

theorem valuation_bound_partition_paths (a b : SampleSpace N) : coordinatePartition I (normLeBoundedContinuousFunction I a b) b := valuation_bound_iff.2 fun _ hn => ite_eq_left hn
theorem ite_eq_right_elim_act_condition (a b : SampleSpace N) : outsidePartition I a (normLeBoundedContinuousFunction I a b) := iff_elim_condition.2 fun _ hn => (ite_eq_right hn).symm

theorem b_identity_elim_act_condition {a b : SampleSpace N} (h : outsidePartition I a b) : normLeBoundedContinuousFunction I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (iff_elim_condition.1 h n hn)]

theorem ite_true_ite_false_eq (c : SampleSpace N) {a b : SampleSpace N} (h : coordinatePartition I a b) : normLeBoundedContinuousFunction I c a = normLeBoundedContinuousFunction I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [normLeBoundedContinuousFunction, hn, ite_true, valuation_bound_iff.1 h n hn]
  · simp only [normLeBoundedContinuousFunction, hn, ite_false]

theorem inter_identity_elim_act_condition (c a : SampleSpace N) : normLeBoundedContinuousFunction I' c (normLeBoundedContinuousFunction I c a) = normLeBoundedContinuousFunction (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [normLeBoundedContinuousFunction, hn, hn']

theorem valuation_bound_bound_elim_act_condition (hd : Disjoint I I') : outsidePartition I ≤ coordinatePartition I' :=
  fun _ _ e => valuation_bound_iff.2 fun n hn => iff_elim_condition.1 e n (Finset.disjoint_right.1 hd hn)

theorem valuation_bound_eq_bot : coordinatePartition I ⊓ outsidePartition I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [valuation_bound_iff.1 e.1 n hn, iff_elim_condition.1 e.2 n hn]

theorem bot_identity_elim_act_condition (h : Y ≤ coordinatePartition I) : Y ⊓ outsidePartition I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans valuation_bound_eq_bot.le)

theorem subring_in_proof_is_supported_on (h : Y.IsSupportedOn I) (le : I ⊆ I') : Y.IsSupportedOn I' := (valuation_bound_bound le).trans h

theorem subring_in_proof_elim_act_condition (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I') : (Y ⊓ Y').IsSupportedOn (I ∪ I') :=
  le_inf (subring_in_proof_is_supported_on h Finset.subset_union_left) (subring_in_proof_is_supported_on h' Finset.subset_union_right)

theorem subring_in_proof_partition_paths (h : Y.IsSupportedOn I) (h' : Y.IsSupportedOn I') : Y.IsSupportedOn (I ∩ I') := fun a b e =>
  Y.trans (h' (valuation_bound_iff.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [normLeBoundedContinuousFunction, ite_eq_left hI, valuation_bound_iff.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [normLeBoundedContinuousFunction, ite_eq_right hI])) (h (valuation_bound_partition_paths a b))

theorem valuation_bound_eq_y (h : Y.IsSupportedOn I) : Y ⊓ outsidePartition I ⊔ coordinatePartition I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ outsidePartition I) a (normLeBoundedContinuousFunction I a b) := ⟨Y.trans e (Y.symm (h (valuation_bound_partition_paths a b))), ite_eq_right_elim_act_condition a b⟩
  exact (Y ⊓ outsidePartition I ⊔ coordinatePartition I).trans (le_sup_left (a := Y ⊓ outsidePartition I) h₁) (le_sup_right (b := coordinatePartition I) (valuation_bound_partition_paths a b))

theorem union_identity_elim_act_condition (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I') (hd : Disjoint I I') :
    Y ⊓ outsidePartition I ⊔ Y' ⊓ outsidePartition I' = Y ⊓ Y' ⊓ outsidePartition (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((valuation_bound_bound_elim_act_condition hd).trans h')
  · exact inf_le_right.trans (hn_le_in_proof Finset.subset_union_left)
  · exact inf_le_right.trans ((valuation_bound_bound_elim_act_condition hd.symm).trans h)
  · exact inf_le_right.trans (hn_le_in_proof Finset.subset_union_right)
  have h₁ : (Y ⊓ outsidePartition I) a (normLeBoundedContinuousFunction I a b) := ⟨Y.trans e.1.1 (Y.symm (h (valuation_bound_partition_paths a b))), ite_eq_right_elim_act_condition a b⟩
  have h₂ : (Y' ⊓ outsidePartition I') (normLeBoundedContinuousFunction I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (valuation_bound_bound_elim_act_condition hd (ite_eq_right_elim_act_condition a b)))) e.1.2, iff_elim_condition.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (iff_elim_condition.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ outsidePartition I') h₁) (le_sup_right (a := Y ⊓ outsidePartition I) h₂)

def ElimActCondition (I : Finset N) (Z : SamplePartition N) : Prop := ∀ c a b, Z a b → Z (normLeBoundedContinuousFunction I c a) (normLeBoundedContinuousFunction I c b)

theorem valuation_bound_elim_act_condition (h : Y.IsSupportedOn I) : ElimActCondition I (Y ⊓ outsidePartition I) := fun c a b e =>
  ⟨Y.trans (h (valuation_bound_partition_paths c a)) (Y.trans e.1 (Y.symm (h (valuation_bound_partition_paths c b)))),
    (outsidePartition I).trans ((outsidePartition I).symm (ite_eq_right_elim_act_condition c a)) (ite_eq_right_elim_act_condition c b)⟩

theorem ElimActCondition.aeval_identity_cat0_geometry (h : ElimActCondition I Z) (h' : ElimActCondition I' Z) : ElimActCondition (I ∩ I') Z := fun c a b e => by
  simpa only [inter_identity_elim_act_condition] using h' c _ _ (h c a b e)

theorem ElimActCondition.z_eq_valuation_bound (h : ElimActCondition I Z) (le : Z ≤ outsidePartition I) : Z = (Z ⊔ coordinatePartition I) ⊓ outsidePartition I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ coordinatePartition I ≤ Setoid.comap (normLeBoundedContinuousFunction I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (normLeBoundedContinuousFunction I a u) (normLeBoundedContinuousFunction I a v)
      rw [ite_true_ite_false_eq a huv]
  have := hle e.1
  change Z (normLeBoundedContinuousFunction I a a) (normLeBoundedContinuousFunction I a b) at this
  rwa [b_identity_elim_act_condition ((outsidePartition I).refl' a), b_identity_elim_act_condition e.2] at this

theorem z_le_inter (h : Z ≤ outsidePartition I) (h' : Z ≤ outsidePartition I') : Z ≤ outsidePartition (I ∩ I') := fun a b e =>
  iff_elim_condition.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [iff_elim_condition.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), iff_elim_condition.1 (h e) n hI]

theorem elim_inr_eq_bot (g : Equiv.Perm (SampleSpace N)) : (⊥ : SamplePartition N).move g = ⊥ := (elimInrPartitionPaths g).map_bot
theorem elim_inr_eq_top (g : Equiv.Perm (SampleSpace N)) : (⊤ : SamplePartition N).move g = ⊤ := (elimInrPartitionPaths g).map_top

theorem move_identity_elim_act_condition {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (outsidePartition I').move g = outsidePartition I' := by
  have split : outsidePartition I' = coordinatePartition I ⊓ outsidePartition (I ∪ I') := by
    refine le_antisymm (le_inf (valuation_bound_bound_elim_act_condition hd.symm) (hn_le_in_proof Finset.subset_union_right)) fun a b e => ?_
    refine iff_elim_condition.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [valuation_bound_iff.1 e.1 n hI, iff_elim_condition.1 e.2 n (by simp [hI, hn])]
  rw [split, SamplePartition.move_identity_split, hg.valuation_bound_identity.1, (hg.mono Finset.subset_union_left).valuation_bound_identity.2]

theorem renaming_i {g r : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (h₁ : (coordinatePartition I).move r = coordinatePartition I')
    (h₂ : (outsidePartition I).move r = outsidePartition I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [elim_inr_iff, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [elim_inr_iff, Equiv.Perm.inv_def] using hg.2 _ _ (elim_inr_iff.1 e)

end ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
