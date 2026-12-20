-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory

private theorem valuation_bound_iff {I : Finset MixedAlphabetIndex} {ω ω' : SampleSpace MixedAlphabetIndex} : coordinatePartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem iff_elim_condition {I : Finset MixedAlphabetIndex} {ω ω' : SampleSpace MixedAlphabetIndex} : outsidePartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure NullCondition (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (I B : Finset MixedAlphabetIndex) : Prop where
  atTopAlgebraMap : (coordinatePartition I).move g = coordinatePartition B
  hMoveIdentity : (outsidePartition I).move g = outsidePartition B

namespace NullCondition
variable {g g' : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {I B B' : Finset MixedAlphabetIndex}

theorem mul (h' : NullCondition g' B B') (h : NullCondition g I B) : NullCondition (g' * g) I B' :=
  ⟨by rw [SamplePartition.move_mul, h.atTopAlgebraMap, h'.atTopAlgebraMap], by rw [SamplePartition.move_mul, h.hMoveIdentity, h'.hMoveIdentity]⟩

theorem fderiv_identity (h : NullCondition g I B) : NullCondition g⁻¹ B I :=
  ⟨by rw [← h.atTopAlgebraMap, ← SamplePartition.move_mul, inv_mul_cancel, SamplePartition.tag_identity_renaming_group],
    by rw [← h.hMoveIdentity, ← SamplePartition.move_mul, inv_mul_cancel, SamplePartition.tag_identity_renaming_group]⟩

theorem move_in_proof (h : NullCondition g I B) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) : (x.move g).IsFiltrationOn B := hx.move h.atTopAlgebraMap h.hMoveIdentity

theorem coeff_iff_move_mul_carry (h : NullCondition g I B) {ω ω' : SampleSpace MixedAlphabetIndex} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← valuation_bound_iff, ← valuation_bound_iff, ← h.atTopAlgebraMap]
  change coordinatePartition I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end NullCondition

section Swap
variable {u : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {B B' : Finset MixedAlphabetIndex}

private def imageInvFunOn (u : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (B B' : Finset MixedAlphabetIndex) (ω : SampleSpace MixedAlphabetIndex) : SampleSpace MixedAlphabetIndex :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem ite_eq_left_eq_move_mul_carry {n : MixedAlphabetIndex} (hn : n ∈ B') (ω : SampleSpace MixedAlphabetIndex) : imageInvFunOn u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem ite_eq_right_disjoint_left_eq (hd : Disjoint B B') {n : MixedAlphabetIndex} (hn : n ∈ B) (ω : SampleSpace MixedAlphabetIndex) :
    imageInvFunOn u B B' ω n = u⁻¹ ω n := by
  rw [imageInvFunOn, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem ite_eq_right_hn_eq {n : MixedAlphabetIndex} (hn : n ∉ B) (hn' : n ∉ B') (ω : SampleSpace MixedAlphabetIndex) :
    imageInvFunOn u B B' ω n = ω n := by
  rw [imageInvFunOn, ite_eq_right hn', ite_eq_right hn]

private theorem involutive_in_proof (hu : NullCondition u B B') (hd : Disjoint B B') :
    Function.Involutive (imageInvFunOn u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [ite_eq_left_eq_move_mul_carry hn', hu.coeff_iff_move_mul_carry.2 (fun m hm => ite_eq_right_disjoint_left_eq hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [ite_eq_right_disjoint_left_eq hd hn, hu.fderiv_identity.coeff_iff_move_mul_carry.2 (fun m hm => ite_eq_left_eq_move_mul_carry hm ω) n hn]
    simp
  · rw [ite_eq_right_hn_eq hn hn', ite_eq_right_hn_eq hn hn']

theorem NullCondition.move_identity_null_condition (hu : NullCondition u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn B → x.move h = x.move u := by
  have inv := involutive_in_proof hu hd
  have on : ∀ Y : SamplePartition MixedAlphabetIndex, Y.IsSupportedOn B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have is_open_mem_target : ∀ ω, Y (imageInvFunOn u B B' ω) (u⁻¹ ω) := fun ω => hY (valuation_bound_iff.2 fun n hn => ite_eq_right_disjoint_left_eq hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (is_open_mem_target ω)) (Y.trans' e (is_open_mem_target ω')),
      fun e => Y.trans' (is_open_mem_target ω) (Y.trans' e (Y.symm' (is_open_mem_target ω')))⟩
  have away : (outsidePartition B).move inv.toPerm = outsidePartition B' := by
    ext ω ω'
    change outsidePartition B (imageInvFunOn u B B' ω) (imageInvFunOn u B B' ω') ↔ _
    rw [iff_elim_condition, iff_elim_condition]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.coeff_iff_move_mul_carry.1 (fun m hm => ?_) n hn
        simpa only [ite_eq_left_eq_move_mul_carry hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [ite_eq_right_hn_eq hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [ite_eq_left_eq_move_mul_carry hn', ite_eq_left_eq_move_mul_carry hn']
        exact hu.coeff_iff_move_mul_carry.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [ite_eq_right_hn_eq hn hn', ite_eq_right_hn_eq hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => iff_elim_condition.2 fun n hn => ?_, fun ω ω' e => valuation_bound_iff.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact ite_eq_right_hn_eq hn.1 hn.2 ω
  · rw [valuation_bound_iff] at e
    change imageInvFunOn u B B' ω n = imageInvFunOn u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [ite_eq_right_disjoint_left_eq hd hn, ite_eq_right_disjoint_left_eq hd hn]
      exact hu.fderiv_identity.coeff_iff_move_mul_carry.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [ite_eq_left_eq_move_mul_carry hn, ite_eq_left_eq_move_mul_carry hn]
      exact hu.coeff_iff_move_mul_carry.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [PartitionPath.move, PartitionPath.move, hx.neg t ht, SamplePartition.move_identity_split, SamplePartition.move_identity_split, away, hu.hMoveIdentity,
        on (x.restrict B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (SampleSpace MixedAlphabetIndex)} {B B' : A → Finset MixedAlphabetIndex}

private theorem move_identity_private (hu : ∀ a ∈ s, NullCondition (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.ack_membership _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, supportEqAlgebraMap, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, hMemInsertSelfMoveIdentity, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).move_identity_null_condition (hd a (Finset.mem_insert_self _ _))
    have matrixTaggedFunctionalRealization : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (hMemInsertSelfMoveIdentity.mono Finset.subset_union_left).mul (supportEqAlgebraMap.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [PartitionPath.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.move_eq_x supportEqAlgebraMap, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (matrixTaggedFunctionalRealization c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).move_in_proof hx).move_eq_x hMemInsertSelfMoveIdentity ((matrixTaggedFunctionalRealization b hb').mono_right Finset.subset_union_right)

theorem move_identity_central_limit_models (hu : ∀ a ∈ s, NullCondition (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, IsRenaming h ∧ ∀ a ∈ s, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, indepFunGt, fix⟩ := n_identity_mixed_alphabet_index (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, supportEqAlgebraMap, -, carry⟩ := renaming_eq_valuation_bound σ (fun n => congrArg (· + 2) (size n)) _ fix
  have matrixTaggedFunctionalRealization : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    indepFunGt.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, hMoveIdentityImage, e⟩ := move_identity_private (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => NullCondition.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => matrixTaggedFunctionalRealization a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, matrixTaggedFunctionalRealization a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(matrixTaggedFunctionalRealization b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, IsRenaming.mul ⟨_, supportEqAlgebraMap.fderiv_identity⟩ ⟨_, hMoveIdentityImage⟩, fun a ha x hx => ?_⟩
  rw [PartitionPath.move_mul, e a ha x hx, ← PartitionPath.move_mul, inv_mul_cancel_left]

def NullConditionMoveCondition (φ : PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex) (I B : Finset MixedAlphabetIndex) : Prop :=
  ∃ g, IsRenaming g ∧ NullCondition g I B ∧ ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn I → φ x = x.move g

namespace NullConditionMoveCondition
variable {φ φ' : PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex} {I B B' : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex}

theorem move_in_proof (h : NullConditionMoveCondition φ I B) (hx : x.IsFiltrationOn I) : (φ x).IsFiltrationOn B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.move_in_proof hx

theorem norm (h : NullConditionMoveCondition φ I B) (hx : x.IsFiltrationOn I) : (φ x).norm = x.norm :=
  let ⟨_, supportEqAlgebraMap, _, e⟩ := h
  e x hx ▸ PartitionPath.IsFinitelySupportedFiltration.move_eq_norm ⟨I, hx⟩ supportEqAlgebraMap

theorem comp (h' : NullConditionMoveCondition φ' B B') (h : NullConditionMoveCondition φ I B) : NullConditionMoveCondition (fun x => φ' (φ x)) I B' :=
  let ⟨g, supportEqAlgebraMap, carry, e⟩ := h
  let ⟨g', closedMoveMulCarry, hPointsIdentity, e'⟩ := h'
  ⟨g' * g, closedMoveMulCarry.mul supportEqAlgebraMap, hPointsIdentity.mul carry, fun x hx => by
    rw [PartitionPath.move_mul, ← e x hx, ← e' _ (h.move_in_proof hx)]⟩
end NullConditionMoveCondition

theorem image_sup_identity_move_mul_carry (c : ℕ) (I : Finset MixedAlphabetIndex) : NullConditionMoveCondition (PartitionPath.mv_polynomial_iff_aeval_arithmetic_action c) I (I.image (MixedAlphabetIndex.supIdentity c)) :=
  let ⟨g, valuationBoundMoveMulCarry, off, e⟩ := move_identity_partition_paths c I
  ⟨g.1, g.2, ⟨valuationBoundMoveMulCarry, off⟩, e⟩

theorem move_in_proof_move_mul_carry {m : ℕ} (c : BlockCopies m) (j : Fin m) (k : Fin (c.q j)) :
    NullConditionMoveCondition (PartitionPath.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.move_coordinatePartition j k, c.move_outsidePartition j k⟩, fun _ _ => rfl⟩

theorem move_identity_move_mul_carry {I : A → Finset MixedAlphabetIndex} {φ φ' : A → PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex}
    (h : ∀ a ∈ s, NullConditionMoveCondition (φ a) (I a) (B a)) (h' : ∀ a ∈ s, NullConditionMoveCondition (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, IsRenaming g ∧ ∀ a ∈ s, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ hPointsIdentity e' using h'
  obtain ⟨r, supportEqAlgebraMap, hr⟩ := move_identity_central_limit_models (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hPointsIdentity a ha).mul (carry a ha).fderiv_identity) hB hB'
  refine ⟨r, supportEqAlgebraMap, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).move_in_proof hx), ← PartitionPath.move_mul, inv_mul_cancel_right, e' a ha x hx]

end ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
