module

public import Borrowing.Design

@[expose] public section

/-! Counting the labels in a sorted prefix. -/
noncomputable section
namespace Borrowing
open Finset Real

variable {n m : ℕ}

/-- Inverse rank of an original label. -/
def rankOf (f : Fin n → ℝ) (i : Fin n) := (Tuple.sortDesc f).symm i

theorem rank_order {f : Fin n → ℝ} {i j : Fin n} (hi : i ≤ j) (h : f j ≤ f i) :
    rankOf f i ≤ rankOf f j := by
  by_contra! hh
  have hj := Tuple.antitone_sortDesc f hh.le
  simp only [rankOf, Function.comp_apply, Equiv.apply_symm_apply] at hj
  have e : j ≤ i := (Tuple.isStable_iff_imp _ _).mp (Tuple.isStable_sortDesc f)
    (le_antisymm h hj) hh.le
  exact hh.ne (congrArg (rankOf f) (le_antisymm e hi))

theorem label_monotone {i l : Fin n} (j : Fin m) (h : i ≤ l) :
    finProdFinEquiv (i,j) ≤ finProdFinEquiv (l,j) := by
  change j.val + m*i.val ≤ j.val + m*l.val
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

def countIn (p : Spectrum m) (k : Fin (n*m)) (j : Fin m) :=
  #{i : Fin n | rankOf (mixture n p) (finProdFinEquiv (i,j)) ≤ k}

/-- The labels in each branch are taken in their original order, including ties. -/
theorem count_iff (p : Spectrum m) (k : Fin (n*m)) (i : Fin n) (j : Fin m) :
    i.val < countIn p k j ↔ rankOf (mixture n p) (finProdFinEquiv (i,j)) ≤ k := by
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  intro u v h huv
  refine le_trans (rank_order (label_monotone j h) ?_) huv
  rw [mixture_pair, mixture_pair]
  exact mul_le_mul_of_nonneg_right (raw_antitone _ h) (sqrt_nonneg _)

theorem count_sum (p : Spectrum m) (k : Fin (n*m)) :
    ∑ j, countIn p k j = k.val + 1 := by
  let f := fun i => if i ≤ k then 1 else (0:ℕ)
  let e := (finProdFinEquiv (m := n) (n := m)).trans (Tuple.sortDesc (mixture n p)).symm
  have h := Equiv.sum_comp e f
  rw [Fintype.sum_prod_type, sum_comm] at h
  unfold countIn
  simp only [card_filter]
  refine h.trans ?_
  have he : (univ.filter fun i => i ≤ k) = Iic k := by ext; simp
  simp only [f, sum_boole, he, Fin.card_Iic, Nat.cast_id]

theorem count_le (p : Spectrum m) (k : Fin (n*m)) (j : Fin m) :
    countIn p k j ≤ k.val+1 :=
  le_trans (single_le_sum (f:= countIn p k) (fun _ _ => Nat.zero_le _) (mem_univ j))
    (count_sum p k).le

theorem count_le_slots (p : Spectrum m) (k : Fin (n*m)) (j : Fin m) :
    countIn p k j ≤ n := by
  unfold countIn
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The last selected position in a nonempty branch controls the sorted value. -/
theorem last_selected (p : Spectrum m) (k : Fin (n*m)) (j : Fin m)
    (hj : 0 < countIn p k j) :
    sorted (mixture n p) k ≤ sample (frequency n) (countIn p k j) * √(p j) := by
  let l : Fin n := ⟨countIn p k j - 1, by have := count_le_slots p k j; omega⟩
  have he : (l.val:ℝ)+1 = countIn p k j := by
    exact_mod_cast (show l.val + 1 = countIn p k j by simp [l,Nat.sub_add_cancel hj])
  have h := Tuple.antitone_sortDesc (mixture n p)
    ((count_iff p k l j).mp (by dsimp [l]; omega))
  change sorted _ k ≤ mixture n p (Tuple.sortDesc _ (rankOf _ _)) at h
  simpa only [rankOf, Equiv.apply_symm_apply, mixture_pair, raw, he] using h

theorem next_unselected (p : Spectrum m) (k : Fin (n*m)) (j : Fin m)
    (hj : countIn p k j < n) :
    sample (frequency n) (countIn p k j + 1) * √(p j) ≤ sorted (mixture n p) k := by
  let l : Fin n := ⟨countIn p k j,hj⟩
  have h := Tuple.antitone_sortDesc (mixture n p) (le_of_not_ge
    (mt (count_iff p k l j).mpr (lt_irrefl _)))
  change mixture n p (Tuple.sortDesc _ (rankOf _ _)) ≤ sorted _ k at h
  simpa only [rankOf, Equiv.apply_symm_apply, mixture_pair, raw, l] using h

theorem full_branch (p : Spectrum m) (k : Fin (n*m)) (j : Fin m)
    (hj : countIn p k j = k.val+1) :
    sample (frequency n) (k.val+1) * √(p j) ≤ sorted (mixture n p) k := by
  have hsum : (∑ j, countIn p k j) = countIn p k j := (count_sum _ _).trans hj.symm
  let l : Fin n := ⟨k.val, by have := count_le_slots p k j; omega⟩
  let pair := finProdFinEquiv.symm (Tuple.sortDesc (mixture n p) k)
  have hp : pair.1.val < countIn p k pair.2 := by
    rw [count_iff]
    change (Tuple.sortDesc _).symm (finProdFinEquiv pair) ≤ _
    unfold pair
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have eq : pair.2 = j := by
    by_contra hne
    have h := sum_le_sum_of_subset_of_nonneg
      (show ({pair.2,j} : Finset (Fin m)) ⊆ univ from subset_univ _)
      (fun z _ _ => Nat.zero_le (countIn p k z))
    rw [sum_pair hne,hsum] at h
    omega
  rw [eq, hj] at hp
  have h : pair.1 ≤ l := Nat.le_of_lt_succ hp
  change raw n l * √(p j) ≤ mixture n p (Tuple.sortDesc _ k)
  conv_rhs => rw [← finProdFinEquiv.apply_symm_apply (Tuple.sortDesc _ k)]
  change _ ≤ mixture n p (finProdFinEquiv (pair.1,pair.2))
  rw [mixture_pair,eq]
  exact mul_le_mul_of_nonneg_right (raw_antitone n h) (sqrt_nonneg _)

end Borrowing
