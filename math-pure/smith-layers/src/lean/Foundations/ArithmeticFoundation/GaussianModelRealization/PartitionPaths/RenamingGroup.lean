-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.Restrict
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.EquivPerm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

universe u



section General
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (SampleSpace N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := ElimCondition.renaming_in_proof h le
theorem Renaming.mul {g h : Equiv.Perm (SampleSpace N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (outsidePartition I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.fderiv_identity {g : Equiv.Perm (SampleSpace N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  RenamingMemFinsetImageTheory.renaming_in_proof_local hg
theorem Renaming.ack_membership (I : Finset N) : Renaming (1 : Equiv.Perm (SampleSpace N)) I :=
  ⟨fun _ => (outsidePartition I).refl' _, fun _ _ h => h⟩
theorem IsRenaming.mul {g h : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) (hh : IsRenaming h) :
    IsRenaming (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, hJImpl⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (hJImpl.mono Finset.subset_union_right)⟩

def subgroupEquivRenamingGroup (I : Finset N) : Subgroup (Equiv.Perm (SampleSpace N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.ack_membership I
  inv_mem' := Renaming.fderiv_identity

def renamingGroup (N : Type) [CoordinateAlphabet N] [DecidableEq N] : Subgroup (Equiv.Perm (SampleSpace N)) where
  carrier := {g | IsRenaming g}
  mul_mem' := IsRenaming.mul
  one_mem' := ⟨∅, Renaming.ack_membership ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.fderiv_identity⟩

theorem subgroup_equiv_renaming_group (I : Finset N) : Finite (subgroupEquivRenamingGroup I) :=
  Finite.of_injective (fun g : subgroupEquivRenamingGroup I => RenamingMemFinsetImageTheory.subRestrict I g.1) fun g g' e =>
    Subtype.ext (RenamingMemFinsetImageTheory.g_identity_restrict g.2 g'.2 e)
theorem renamingGroup.adjoin_integral_closure_renaming_group (s : Finset (renamingGroup N)) : Finite (Subgroup.closure (s : Set (renamingGroup N))) := by
  choose I hI using fun g : renamingGroup N => (g.2 : IsRenaming g.1)
  have le : Subgroup.closure (s : Set (renamingGroup N)) ≤ (subgroupEquivRenamingGroup (s.sup I)).subgroupOf (renamingGroup N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := subgroup_equiv_renaming_group (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (renamingGroup N)) => (⟨g.1.1, le g.2⟩ : subgroupEquivRenamingGroup (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem move_identity_null_condition (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (CoordinateAlphabet.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨RenamingMemFinsetImageTheory.equivPermRestrict I e, RenamingMemFinsetImageTheory.renaming_equiv_perm_restrict e, fun ω n => congrFun (RenamingMemFinsetImageTheory.restrict_identity_restrict e ω) n⟩

theorem SamplePartition.tag_identity_renaming_group (Y : SamplePartition N) : Y.move 1 = Y := rfl
theorem SamplePartition.move_mul (g h : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem SamplePartition.move_identity_split (g : Equiv.Perm (SampleSpace N)) (Y Y' : SamplePartition N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem SamplePartition.move_identity_renaming_group (g : Equiv.Perm (SampleSpace N)) (Y Y' : SamplePartition N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (ElimCondition.elimInrPartitionPaths g).map_sup Y Y'
theorem SamplePartition.move_iff (g : Equiv.Perm (SampleSpace N)) {Y Y' : SamplePartition N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (ElimCondition.elimInrPartitionPaths g).le_iff_le
theorem Renaming.valuation_bound_identity {g : Equiv.Perm (SampleSpace N)} {I : Finset N} (h : Renaming g I) :
    (coordinatePartition I).move g = coordinatePartition I ∧ (outsidePartition I).move g = outsidePartition I :=
  ⟨ElimCondition.elim_inr_identity_elim_inr h h.fderiv_identity, ElimCondition.elim_inr_identity_partition_paths h.fderiv_identity⟩
theorem Renaming.move_eq_x {g : Equiv.Perm (SampleSpace N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : SamplePartition N} (hY : Y.IsSupportedOn I') : Y.move g = Y := by
  ext a b
  exact RenamingMemFinsetImageTheory.subring_iff_restrict hY (RenamingMemFinsetImageTheory.valuation_bound_bound_elim_act_condition hd (h.fderiv_identity.1 a)) (RenamingMemFinsetImageTheory.valuation_bound_bound_elim_act_condition hd (h.fderiv_identity.1 b))
theorem Renaming.move_identity_restrict {g : Equiv.Perm (SampleSpace N)} {I : Finset N} (h : Renaming g I) {Y : SamplePartition N}
    (hY : Y.IsSupportedOn I) : (Y.move g).IsSupportedOn I ∧ partitionEntropy I (Y.move g) = partitionEntropy I Y :=
  ⟨h.valuation_bound_identity.1.ge.trans ((SamplePartition.move_iff g).2 hY), RenamingMemFinsetImageTheory.move_identity_restrict h hY⟩
theorem PartitionPath.tag_identity_renaming_group (x : PartitionPath N) : x.move 1 = x := rfl
theorem PartitionPath.move_mul (g h : Equiv.Perm (SampleSpace N)) (x : PartitionPath N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def univFilterRenamingGroup {α : Type} (I : Finset N) (f : SampleSpace N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (CoordinateAlphabet.size (n : N)) => f (extendByZero I b) = a).card
theorem algebraic_numbers_eq_conj {α : Type} (I : Finset N) (f f' : SampleSpace N → α) (hf : SamplePartition.IsSupportedOn (Setoid.ker f) I)
    (hf' : SamplePartition.IsSupportedOn (Setoid.ker f') I) (h : ∀ a, univFilterRenamingGroup I f a = univFilterRenamingGroup I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := RenamingMemFinsetImageTheory.exists_equiv_perm_restrict (fun b => f (extendByZero I b)) (fun b => f' (extendByZero I b)) h
  refine ⟨RenamingMemFinsetImageTheory.equivPermRestrict I e, RenamingMemFinsetImageTheory.renaming_equiv_perm_restrict e, fun ω => ?_⟩
  have h₁ : f' (extendByZero I (RenamingMemFinsetImageTheory.restrictImpl I (RenamingMemFinsetImageTheory.equivPermRestrict I e ω))) = f' (RenamingMemFinsetImageTheory.equivPermRestrict I e ω) :=
    hf' (RenamingMemFinsetImageTheory.valuation_bound_restrict _)
  have h₂ : f (extendByZero I (RenamingMemFinsetImageTheory.restrictImpl I ω)) = f ω := hf (RenamingMemFinsetImageTheory.valuation_bound_restrict _)
  rw [← h₁, RenamingMemFinsetImageTheory.restrict_identity_restrict, he, h₂]
theorem renaming_eq_valuation_bound (σ : Equiv.Perm N) (hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (coordinatePartition I).move g = coordinatePartition (I.image σ) ∧ (outsidePartition I).move g = outsidePartition (I.image σ) :=
  ⟨RenamingMemFinsetImageTheory.equivPermEquiv σ hσ, RenamingMemFinsetImageTheory.renaming_equiv_perm hσ hS, RenamingMemFinsetImageTheory.equiv_perm_identity_equiv_perm hσ,
    fun I => ⟨RenamingMemFinsetImageTheory.valuation_bound_identity_equiv_perm hσ I, RenamingMemFinsetImageTheory.move_eq_image hσ I⟩⟩
end General

theorem trans_stab (Z : SamplePartition MixedAlphabetIndex) {g h : renamingGroup MixedAlphabetIndex} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem stab_in_proof_renaming_group (Z : SamplePartition MixedAlphabetIndex) {g : renamingGroup MixedAlphabetIndex} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def adjoinLeSubmodule (Z : SamplePartition MixedAlphabetIndex) : Subgroup (renamingGroup MixedAlphabetIndex) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => trans_stab Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => stab_in_proof_renaming_group Z hg

theorem n_identity_mixed_alphabet_index (J A : Finset MixedAlphabetIndex) : ∃ σ : Equiv.Perm MixedAlphabetIndex, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := RenamingMemFinsetImageTheory.n_identity_mixed_alphabet_index J A

def MixedAlphabetIndex.supIdentity (c : ℕ) (n : MixedAlphabetIndex) : MixedAlphabetIndex := (n.1, Nat.pair c n.2)
theorem MixedAlphabetIndex.sup_identity_iff {c c' : ℕ} {n n' : MixedAlphabetIndex} (h : MixedAlphabetIndex.supIdentity c n = MixedAlphabetIndex.supIdentity c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def MixedAlphabetIndex.finrankBound (c : ℕ) (ω : SampleSpace MixedAlphabetIndex) : SampleSpace MixedAlphabetIndex := fun n => ω (MixedAlphabetIndex.supIdentity c n)
def MixedAlphabetIndex.elimInrRenamingGroup (c : ℕ) : SamplePartition MixedAlphabetIndex := Setoid.ker fun (ω : SampleSpace MixedAlphabetIndex) (n : {n // ∀ m, MixedAlphabetIndex.supIdentity c m ≠ n}) => ω n
def PartitionPath.mv_polynomial_iff_aeval_arithmetic_action (c : ℕ) (x : PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex := fun t =>
  if t ≤ 0 then Setoid.comap (MixedAlphabetIndex.finrankBound c) (x t) ⊓ MixedAlphabetIndex.elimInrRenamingGroup c else Setoid.comap (MixedAlphabetIndex.finrankBound c) (x t)
private theorem setoid_eq_image (c : ℕ) (I : Finset MixedAlphabetIndex) :
    Setoid.comap (MixedAlphabetIndex.finrankBound c) (outsidePartition I) ⊓ MixedAlphabetIndex.elimInrRenamingGroup c = outsidePartition (I.image (MixedAlphabetIndex.supIdentity c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ElimCondition.iff_elim_condition.2 fun n hn => ?_
    by_cases copy : ∃ m, MixedAlphabetIndex.supIdentity c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact ElimCondition.iff_elim_condition.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨ElimCondition.iff_elim_condition.2 fun m hm => ElimCondition.iff_elim_condition.1 h (MixedAlphabetIndex.supIdentity c m) fun mem => ?_,
      funext fun n => ElimCondition.iff_elim_condition.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((MixedAlphabetIndex.sup_identity_iff e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem move_identity_partition_paths (c : ℕ) (I : Finset MixedAlphabetIndex) : ∃ g : renamingGroup MixedAlphabetIndex,
    (coordinatePartition I).move g.1 = coordinatePartition (I.image (MixedAlphabetIndex.supIdentity c)) ∧ (outsidePartition I).move g.1 = outsidePartition (I.image (MixedAlphabetIndex.supIdentity c)) ∧
      ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn I → x.mv_polynomial_iff_aeval_arithmetic_action c = x.move g.1 := by
  obtain ⟨σ, S, keep, hSetoidEqMove, fix⟩ :=
    RenamingMemFinsetImageTheory.n_identity_inj_on I (MixedAlphabetIndex.supIdentity c) (fun _ _ _ _ e => (MixedAlphabetIndex.sup_identity_iff e).2) fun _ _ => rfl
  obtain ⟨g, hg, encodeBound, atTopAlgebraMap⟩ := renaming_eq_valuation_bound σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (MixedAlphabetIndex.supIdentity c) := Finset.image_congr hSetoidEqMove
  have agree (ω : SampleSpace MixedAlphabetIndex) : coordinatePartition I (MixedAlphabetIndex.finrankBound c ω) (g.symm ω) :=
    ElimCondition.valuation_bound_iff.2 fun n hn => Fin.ext <| by
      rw [← encodeBound (g.symm ω) n, g.apply_symm_apply]
      exact RenamingMemFinsetImageTheory.label_eq ω (hSetoidEqMove n hn).symm
  have comap_eq {Y : SamplePartition MixedAlphabetIndex} (hY : Y.IsSupportedOn I) : Setoid.comap (MixedAlphabetIndex.finrankBound c) Y = Y.move g := by
    ext a b
    exact RenamingMemFinsetImageTheory.subring_iff_restrict hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (atTopAlgebraMap I).1, image ▸ (atTopAlgebraMap I).2, fun x hx => funext fun t => ?_⟩
  change PartitionPath.mv_polynomial_iff_aeval_arithmetic_action c x t = SamplePartition.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [PartitionPath.mv_polynomial_iff_aeval_arithmetic_action, ite_eq_left ht, hx.neg t ht, SamplePartition.move_identity_split, (atTopAlgebraMap I).2, image, ← setoid_eq_image,
      ← comap_eq (Y := x.restrict I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [PartitionPath.mv_polynomial_iff_aeval_arithmetic_action, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end ArithmeticProofFramework
