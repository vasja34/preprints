-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.BlockCopies
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.MulIdentity
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.KerMkEqBijectiveOfFiniteTheory

theorem disjoint_eq_move (I : Finset MixedAlphabetIndex) : ∃ (I' : Finset MixedAlphabetIndex) (g : renamingGroup MixedAlphabetIndex), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (coordinatePartition I).move g.1 = coordinatePartition I' ∧ (outsidePartition I).move g.1 = outsidePartition I' := by
  obtain ⟨σ, size, -, indepFunGt, fix⟩ := n_identity_mixed_alphabet_index I ∅
  obtain ⟨g, hg, -, move⟩ := renaming_eq_valuation_bound σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, indepFunGt.symm.mono_left Finset.subset_union_right, hg, move I⟩

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N}

private theorem filter_identity_disjoint_eq_move {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (p : SampleSpace N → Prop) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun a => p (g (extendByZero I a))) = ContinuousDifferentiableCondition.degreeOfEqMinpoly fun a => p (extendByZero I a) := by
  classical
  let e : ((n : I) → Fin (CoordinateAlphabet.size (n : N))) → (n : I) → Fin (CoordinateAlphabet.size (n : N)) :=
    fun a n => g (extendByZero I a) n
  have comm : ∀ a, extendByZero I (e a) = g (extendByZero I a) := fun a => funext fun n => by
    by_cases hn : n ∈ I
    · simp [extendByZero, hn, e]
    · rw [ElimCondition.iff_elim_condition.1 (hg.1 _) n hn]
      simp [extendByZero, hn]
  have inj : Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [extendByZero] using this
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]

private theorem mul_identity_disjoint_eq_move {α β : Type} (f : SampleSpace N → α) (f' : SampleSpace N → β)
    (h : partitionEntropy I (Setoid.ker f ⊓ Setoid.ker f') = partitionEntropy I (Setoid.ker f) + partitionEntropy I (Setoid.ker f')) (a : α) (b : β) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun c => (f (extendByZero I c), f' (extendByZero I c)) = (a, b)) =
      ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun c => f (extendByZero I c) = a) * ContinuousDifferentiableCondition.degreeOfEqMinpoly fun c => f' (extendByZero I c) = b := by
  have ker : ∀ {γ : Type} (k : SampleSpace N → γ), partitionEntropy I (Setoid.ker k) = ContinuousDifferentiableCondition.H fun c => k (extendByZero I c) := fun k =>
    (size_gt_quotient I _).trans (ContinuousDifferentiableCondition.le_antisymm_unfold_eq fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair : Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using ContinuousDifferentiableCondition.mul_identity_partition_paths h a b

theorem renaming_eq_move {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I) {g : Equiv.Perm (SampleSpace N)}
    (hg : Renaming g I) (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y')
    (h' : partitionEntropy I (Y ⊓ Y'.move g) = partitionEntropy I Y + partitionEntropy I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker : Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.move_identity_restrict hY').1
  obtain ⟨k, hk, e⟩ := algebraic_numbers_eq_conj I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := mul_identity_disjoint_eq_move (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only [Setoid.ker_mk_eq] using h) a b
      have ackMembershipLeCard := mul_identity_disjoint_eq_move (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun c => Quotient.mk Y' (g.symm (extendByZero I c)) = b) = _ from
        filter_identity_disjoint_eq_move hg.fderiv_identity fun ω => Quotient.mk Y' ω = b, ← law, ContinuousDifferentiableCondition.degreeOfEqMinpoly, ContinuousDifferentiableCondition.degreeOfEqMinpoly,
        div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at ackMembershipLeCard
      unfold univFilterRenamingGroup
      convert ackMembershipLeCard.symm
  have back : ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [ElimCondition.elim_inr_iff, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [ElimCondition.elim_inr_iff, ElimCondition.elim_inr_iff, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]

theorem disjoint_eq_move_partition_paths {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I)
    (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    ∃ (k : renamingGroup MixedAlphabetIndex) (I' : Finset MixedAlphabetIndex), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).IsSupportedOn I' := by
  obtain ⟨I', g, hd, hg, hSetoidDisjointEqMove, -⟩ := disjoint_eq_move I
  have left : I ⊆ I ∪ I' := Finset.subset_union_left
  have on : (Y'.move g.1).IsSupportedOn I' := hSetoidDisjointEqMove.ge.trans ((SamplePartition.move_iff _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := renaming_eq_move ((ElimCondition.valuation_bound_bound left).trans hY)
    ((ElimCondition.valuation_bound_bound left).trans hY') hg
    (by rw [disjoint_sdiff_le_top_eq left (le_inf hY hY'), disjoint_sdiff_le_top_eq left hY, disjoint_sdiff_le_top_eq left hY', h])
    (by rw [union_eq_add_disjoint_sdiff_le_top_eq hd hY on, disjoint_sdiff_le_top_eq left hY, disjoint_sdiff_le_top_eq Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩

end ArithmeticProofFramework.KerMkEqBijectiveOfFiniteTheory
