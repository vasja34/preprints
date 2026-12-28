module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace LocalPrices

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

variable {ι : Type*}

/-- From (U ∩ A) + (W ∩ A) ⊆ (U + W) ∩ A. -/
theorem intersect_super (U W A : L) :
    val (U ⊓ A) + val (W ⊓ A) ≤ val ((U ⊔ W) ⊓ A) + val ((U ⊓ W) ⊓ A) := by
  have h : (U ⊓ A) ⊔ (W ⊓ A) ≤ (U ⊔ W) ⊓ A := by
    exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have t := val_sup_add_val_inf (U ⊓ A) (W ⊓ A)
  have k : (U ⊓ A) ⊓ (W ⊓ A) = U ⊓ W ⊓ A := by
    simp [inf_left_comm,inf_comm]
  rw [k] at t
  linarith [strict.monotone h]

theorem join_contract (s : Finset ι) (F G : ι → L) (h : ∀ i ∈ s, F i ≤ G i) :
    (∑ i ∈ s, val (F i)) - val (⨆ i ∈ s, F i) ≤
    (∑ i ∈ s, val (G i)) - val (⨆ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have r : ∀ i ∈ s, F i ≤ G i := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have a : (⨆ j ∈ s, F j) ≤ ⨆ j ∈ s, G j :=
      iSup₂_mono (fun j hj => r j hj)
    have b := strict.monotone (inf_le_inf (h i (Finset.mem_insert_self i s)) a)
    rw [Finset.sum_insert hi,Finset.sum_insert hi, Finset.iSup_insert,Finset.iSup_insert]
    linarith [ih r,val_sup_add_val_inf (F i) (⨆ j ∈ s, F j),
      val_sup_add_val_inf (G i) (⨆ j ∈ s, G j)]

theorem first_incidence (s : Finset ι) (U : L) (A : ι → L) :
    (∑ i ∈ s, val (U ⊓ A i)) - val U ≤
    (∑ i ∈ s, val (A i)) - val (⨆ i ∈ s, A i) := by
  have h : (⨆ i ∈ s, U ⊓ A i) ≤ U := iSup₂_le (fun _ _ => inf_le_left)
  exact (sub_le_sub_left (strict.monotone h) _).trans
    (join_contract s (fun i => U ⊓ A i) A (fun _ _ => inf_le_right))

theorem meet_charge (s : Finset ι) (U : L) (A : ι → L) :
    (∑ i ∈ s, val (U ⊓ A i)) + val U ≤
    (s.card : ℝ)*val U + val (U ⊓ (⨅ i ∈ s, A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := intersect_super (A i) (⨅ j ∈ s, A j) U
    have b := strict.monotone
      (inf_le_right : (A i ⊔ (⨅ j ∈ s, A j)) ⊓ U ≤ U)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Finset.iInf_insert]
    rw [Nat.cast_add, Nat.cast_one]
    rw [inf_comm (A i) U,inf_comm (⨅ j ∈ s, A j) U,
      inf_comm (A i ⊓ (⨅ j ∈ s,A j)) U] at h
    linarith

theorem second_incidence (s : Finset ι) (U : L) (A : ι → L) :
    (∑ i ∈ s, val (U ⊓ A i)) - ((s.card : ℝ)-1)*val U ≤
    val (⨅ i ∈ s, A i) := by
  have b := strict.monotone (inf_le_right : U ⊓ (⨅ i ∈ s, A i) ≤ ⨅ i ∈ s, A i)
  linarith [meet_charge s U A]

theorem surviving (s : Finset ι) (U : L) (A : ι → L) (e : ι → ℝ)
    (limit : ∀ i ∈ s, val U-val (U ⊓ A i) ≤ e i)
    (enough : ∑ i ∈ s, e i ≤ val U/2) :
    val U/2 ≤ val (U ⊓ (⨅ i ∈ s, A i)) := by
  have h := (Finset.sum_le_sum limit).trans enough
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  linarith [meet_charge s U A]

end LocalPrices
