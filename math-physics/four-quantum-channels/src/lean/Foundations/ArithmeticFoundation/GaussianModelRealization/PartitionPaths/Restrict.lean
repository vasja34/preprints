-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.RenamingMemFinsetImageTheory
open ElimCondition

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (SampleSpace N)}

abbrev SizeCarrierRestrict (I : Finset N) : Type := (n : I) → Fin (CoordinateAlphabet.size (n : N))

def restrictImpl (I : Finset N) (ω : SampleSpace N) : SizeCarrierRestrict I := fun n => ω n

def sizeCarrier (I : Finset N) (ω : SampleSpace N) (a : SizeCarrierRestrict I) : SampleSpace N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem valuation_bound_iff_restrict {ω ω' : SampleSpace N} : coordinatePartition I ω ω' ↔ restrictImpl I ω = restrictImpl I ω' := Iff.rfl

theorem restrict_eq_a_restrict (ω : SampleSpace N) (a : SizeCarrierRestrict I) : restrictImpl I (sizeCarrier I ω a) = a :=
  funext fun n => by simp [restrictImpl, sizeCarrier]

theorem size_carrier_restrict (ω : SampleSpace N) (a : SizeCarrierRestrict I) : outsidePartition I (sizeCarrier I ω a) ω :=
  iff_elim_condition.2 fun n hn => by simp [sizeCarrier, hn]

theorem restrict_eq_a (a : SizeCarrierRestrict I) : restrictImpl I (extendByZero I a) = a :=
  funext fun n => by simp [restrictImpl, extendByZero]

theorem renaming_in_proof_restrict (a b : SizeCarrierRestrict I) : outsidePartition I (extendByZero I a) (extendByZero I b) :=
  iff_elim_condition.2 fun n hn => by simp [extendByZero, hn]

theorem valuation_bound_restrict (ω : SampleSpace N) : coordinatePartition I (extendByZero I (restrictImpl I ω)) ω :=
  valuation_bound_iff_restrict.2 (restrict_eq_a _)

theorem exacts_eq_restrict {ω ω' : SampleSpace N} (h : coordinatePartition I ω ω') (h' : outsidePartition I ω ω') : ω = ω' := by
  funext n
  by_cases hn : n ∈ I
  exacts [valuation_bound_iff.1 h n hn, iff_elim_condition.1 h' n hn]

theorem valuation_bound_bound_elim_act_condition (hd : Disjoint I I') : outsidePartition I ≤ coordinatePartition I' :=
  fun _ _ e => valuation_bound_iff.2 fun n hn => iff_elim_condition.1 e n (Finset.disjoint_right.1 hd hn)

def subRestrict (I : Finset N) (g : Equiv.Perm (SampleSpace N)) (a : SizeCarrierRestrict I) : SizeCarrierRestrict I :=
  restrictImpl I (g (extendByZero I a))

theorem to_nn_real_identity_restrict (hg : Renaming g I) (ω : SampleSpace N) : restrictImpl I (g ω) = subRestrict I g (restrictImpl I ω) :=
  (hg.2 _ _ (valuation_bound_restrict ω)).symm

theorem injective_in_proof_restrict (hg : Renaming g I) : Function.Injective (subRestrict I g) := by
  intro a b e
  have hoff : outsidePartition I (g (extendByZero I a)) (g (extendByZero I b)) :=
    (outsidePartition I).trans (hg.1 _) ((outsidePartition I).trans (renaming_in_proof_restrict a b) ((outsidePartition I).symm (hg.1 _)))
  have := g.injective (exacts_eq_restrict (valuation_bound_iff_restrict.2 e) hoff)
  rw [← restrict_eq_a a, this, restrict_eq_a]

theorem g_identity_restrict {g' : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : subRestrict I g = subRestrict I g') : g = g' := by
  ext1 ω
  refine exacts_eq_restrict (valuation_bound_iff_restrict.2 ?_) ((outsidePartition I).trans (hg.1 ω) ((outsidePartition I).symm (hg'.1 ω)))
  rw [to_nn_real_identity_restrict hg, to_nn_real_identity_restrict hg', e]

theorem renaming_in_proof_local (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => injective_in_proof_restrict hg ?_⟩
  · simpa using (outsidePartition I).symm (hg.1 (g.symm ω))
  · change subRestrict I g (restrictImpl I _) = subRestrict I g (restrictImpl I _)
    rw [← to_nn_real_identity_restrict hg, ← to_nn_real_identity_restrict hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e

def equivPermPartitionPaths (hg : Renaming g I) : Equiv.Perm (SizeCarrierRestrict I) :=
  Equiv.ofBijective (subRestrict I g) (injective_in_proof_restrict hg).bijective_of_finite

theorem valuation_bound_equiv_perm (hg : Renaming g I) (a : SizeCarrierRestrict I) :
    coordinatePartition I (extendByZero I (equivPermPartitionPaths hg a)) (g (extendByZero I a)) := valuation_bound_restrict _

theorem size_carrier_identity_restrict (e : Equiv.Perm (SizeCarrierRestrict I)) (ω : SampleSpace N) :
    sizeCarrier I (sizeCarrier I ω (e (restrictImpl I ω))) (e.symm (restrictImpl I (sizeCarrier I ω (e (restrictImpl I ω))))) = ω := by
  refine exacts_eq_restrict (I := I) (valuation_bound_iff_restrict.2 ?_) ((outsidePartition I).trans (size_carrier_restrict _ _) (size_carrier_restrict _ _))
  rw [restrict_eq_a_restrict, restrict_eq_a_restrict, e.symm_apply_apply]

def equivPermRestrict (I : Finset N) (e : Equiv.Perm (SizeCarrierRestrict I)) : Equiv.Perm (SampleSpace N) where
  toFun ω := sizeCarrier I ω (e (restrictImpl I ω))
  invFun ω := sizeCarrier I ω (e.symm (restrictImpl I ω))
  left_inv := size_carrier_identity_restrict e
  right_inv := size_carrier_identity_restrict e.symm

theorem restrict_identity_restrict (e : Equiv.Perm (SizeCarrierRestrict I)) (ω : SampleSpace N) :
    restrictImpl I (equivPermRestrict I e ω) = e (restrictImpl I ω) := restrict_eq_a_restrict _ _

theorem renaming_equiv_perm_restrict (e : Equiv.Perm (SizeCarrierRestrict I)) : Renaming (equivPermRestrict I e) I := by
  refine ⟨fun ω => size_carrier_restrict _ _, fun ω ω' h => valuation_bound_iff_restrict.2 ?_⟩
  rw [restrict_identity_restrict, restrict_identity_restrict, valuation_bound_iff_restrict.1 h]

theorem subring_iff_restrict {Y : SamplePartition N} (hY : Y.IsSupportedOn I) {a a' b b' : SampleSpace N} (ha : coordinatePartition I a a') (hb : coordinatePartition I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩

theorem move_identity_restrict (hg : Renaming g I) {Y : SamplePartition N} (hY : Y.IsSupportedOn I) : partitionEntropy I (Y.move g) = partitionEntropy I Y := by
  classical
  have hg' := renaming_in_proof_local hg
  unfold partitionEntropy
  refine Fintype.expect_equiv (equivPermPartitionPaths hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (equivPermPartitionPaths hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (subring_iff_restrict hY (valuation_bound_equiv_perm hg' a) (valuation_bound_equiv_perm hg' b)).symm

theorem exists_equiv_perm_restrict {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a : α) : {b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩

end ArithmeticProofFramework.RenamingMemFinsetImageTheory
