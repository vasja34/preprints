module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace IndependentGroups

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


variable {ι γ : Type*}

def gain (A X : L) := val (A ⊔ X) - val A

theorem gain_identity (A X : L) : gain A X = val X - val (A ⊓ X) := by
  unfold gain
  linarith [val_sup_add_val_inf A X]

theorem gain_nonnegative (A X : L) : 0 ≤ gain A X :=
  sub_nonneg.mpr (strict.monotone le_sup_left)

theorem gain_antitone {A B : L} (h : A ≤ B) (X : L) : gain B X ≤ gain A X := by
  rw [gain_identity, gain_identity]
  exact sub_le_sub_left (strict.monotone (inf_le_inf_right _ h)) _

theorem one_reference (E : ι → L) (s : Finset ι) (H : L) :
    val (H ⊔ s.sup E) ≤ val H + ∑ i ∈ s, gain H (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, sup_comm (E i), ←sup_assoc]
    have h := gain_antitone (show H ≤ H ⊔ s.sup E from le_sup_left) (E i)
    unfold gain at *
    linarith

theorem fractional [DecidableEq ι] (E : ι → L) (s : Finset ι) (G : Finset γ)
    (I : γ → Finset ι) (w : γ → ℝ) (pos : ∀ j ∈ G, 0 ≤ w j)
    (cover : ∀ i ∈ s, 1 ≤ ∑ j ∈ G, if i ∈ I j then w j else 0) :
    val (s.sup E) ≤ ∑ j ∈ G, w j * val ((s ∩ I j).sup E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CompleteRankLattice.val_bot]
  | @insert i s hi ih =>
    have base := ih (fun k hk => cover k (Finset.mem_insert_of_mem hk))
    have paid := mul_le_mul_of_nonneg_right (cover i (Finset.mem_insert_self i s))
      (gain_nonnegative (s.sup E) (E i))
    rw [one_mul, Finset.sum_mul] at paid
    have total := add_le_add base paid
    rw [←Finset.sum_add_distrib] at total
    rw [Finset.sup_insert, sup_comm]
    calc
      _ = val (s.sup E) + gain (s.sup E) (E i) := by unfold gain; ring
      _ ≤ _ := total
      _ ≤ _ := by
        refine Finset.sum_le_sum ?_
        intro j hj
        by_cases h : i ∈ I j
        · have sub : (s ∩ I j).sup E ≤ s.sup E :=
            Finset.sup_mono (Finset.inter_subset_left)
          have eq : insert i s ∩ I j = insert i (s ∩ I j) := by ext k; by_cases e : k = i <;> simp [e,h]
          rw [eq, Finset.sup_insert, sup_comm, ite_eq_left h, ←mul_add]
          apply mul_le_mul_of_nonneg_left _ (pos j hj)
          have a := gain_antitone sub (E i)
          unfold gain at *
          linarith
        · have eq : insert i s ∩ I j = s ∩ I j := by ext k; by_cases e : k = i <;> simp [e,h]
          simp [h,eq]

theorem payment [DecidableEq ι] (E : ι → L) (s : Finset ι) (G : Finset γ)
    (I : γ → Finset ι) (w : γ → ℝ) (H : γ → L) (pos : ∀ j ∈ G, 0 ≤ w j)
    (cover : ∀ i ∈ s, 1 ≤ ∑ j ∈ G, if i ∈ I j then w j else 0) :
    val (s.sup E) ≤ ∑ j ∈ G, w j * (val (H j) + ∑ i ∈ s ∩ I j, gain (H j) (E i)) := by
  refine (fractional E s G I w pos cover).trans (Finset.sum_le_sum fun j hj => ?_)
  apply mul_le_mul_of_nonneg_left _ (pos j hj)
  exact (strict.monotone le_sup_right).trans (one_reference E _ _)

theorem price_floor (J : Finset γ) (w size charge : γ → ℝ) (B : ℝ)
    (h : 0 ≤ B) (hw : ∀ j ∈ J, 0 ≤ w j) (hs : 1 ≤ ∑ j ∈ J, w j * size j)
    (low : ∀ j ∈ J, size j * B ≤ charge j) :
    B ≤ ∑ j ∈ J, w j * charge j := by
  have aux := mul_le_mul_of_nonneg_right hs h
  rw [one_mul, Finset.sum_mul] at aux
  refine aux.trans (Finset.sum_le_sum fun j hj => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (low j hj) (hw j hj)

end IndependentGroups
