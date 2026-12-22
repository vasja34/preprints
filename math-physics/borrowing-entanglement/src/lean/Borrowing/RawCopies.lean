module

public import Borrowing.Shift

@[expose] public section

/-! The unsorted comparison and the true, sorted cost. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {q n m : ℕ}

def rearrange (w : Catalyst n) : Catalyst n :=
  ⟨sorted w, fun _ => w.nonneg _, (sum_sorted w (fun t => t^2)).trans w.unit⟩

theorem rearrange_ordered (w : Catalyst n) : Antitone (rearrange w) :=
  Tuple.antitone_sortDesc _

theorem rearrange_branch (w : Catalyst n) (p : Spectrum m) :
    branch (rearrange w) p = branch w p := by
  apply ordered_ext (branch_ordered _ _) (branch_ordered _ _)
  intro f
  rw [sum_branch,sum_branch]
  exact sum_sorted w (fun t => ∑ j, f (t * √(p j)))

theorem rearrange_copy (w : Catalyst n) (q : ℕ) [NeZero q] :
    copyError (rearrange w) q = copyError w q := by
  simp only [copyError,cost,rearrange_branch]

def pad (w : Catalyst n) (q : ℕ) (i : Fin (n*q)) := extended w i

theorem pad_sorted (w : Catalyst n) (q : ℕ) [NeZero q] :
    sorted (pad w q) = branch w (purePair q) := by
  rw [← rearrange_branch w,branch_pure _ (rearrange_ordered _)]
  apply ordered_ext (Tuple.antitone_sortDesc _)
    (fun _ _ hij => extended_monotone (rearrange w).nonneg (rearrange_ordered _) hij)
  intro f
  have h := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne q))
  change ∑ i, f (sorted (pad w q) i) = _
  rw [sum_sorted,pad_sum,extended_sum _ f h]
  exact congrArg (· + _) (sum_sorted w f).symm
where
  pad_sum (f : ℝ → ℝ) : ∑ i, f (pad w q i) = ∑ i, f (w i)+((n*q-n:ℕ):ℝ)*f 0 :=
    extended_sum w f (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne q)))

def rawCopy (q n : ℕ) (u : ℕ → ℝ) :=
  (∑ i ∈ range n, u i * u (i/q)) / √q

theorem uniform_entry (w : Catalyst n) (q : ℕ) [NeZero q] (i : Fin (n*q)) :
    product w (uniform q) i = extended w (i.val/q) / √q := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  simp only [product,finProdFinEquiv_symm_apply,uniform,sqrt_inv,
    div_eq_mul_inv,one_mul, extended,dite_eq_left ((Nat.div_lt_iff_lt_mul hq).mpr i.isLt)]
  rfl

theorem raw_copy_sum (w : Catalyst n) (q : ℕ) [NeZero q] :
    rawCopy q n (extended w) = ∑ i, pad w q i * product w (uniform q) i := by
  have h := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne q))
  simp only [pad,uniform_entry,div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => extended w i * extended w (i/q)),
    ← sum_range_add_sum_Ico _ h]
  have he : ∑ i ∈ Ico n (n*q), extended w i * extended w (i/q) = 0 := by
    exact sum_eq_zero fun i hi => by rw [extended_off w (mem_Ico.mp hi).1,zero_mul]
  rw [he,add_zero,rawCopy,div_eq_mul_inv]

theorem raw_le_overlap (w : Catalyst n) (q : ℕ) [NeZero q] :
    rawCopy q n (extended w) ≤ overlap w (purePair q) (uniform q) := by
  have h (i) : 0 ≤ pad w q i := by
    unfold pad extended
    split
    · exact w.nonneg _
    exact le_rfl
  rw [raw_copy_sum]
  have ht := sorting_overlap h (product_nonneg w (uniform q))
  rw [pad_sorted] at ht
  exact ht

theorem raw_of_ordered (w : Catalyst n) (hs : Antitone w) (q : ℕ) [NeZero q] :
    rawCopy q n (extended w) = overlap w (purePair q) (uniform q) := by
  rw [raw_copy_sum,overlap,branch_pure _ hs,branch_uniform _ hs]
  apply sum_congr rfl
  intro i _
  rw [uniform_entry,extended,dite_eq_left
    ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne q))).mpr i.isLt)]
  rfl

theorem raw_rearranged (w : Catalyst n) (q : ℕ) [NeZero q] :
    rawCopy q n (extended (rearrange w)) = overlap w (purePair q) (uniform q) := by
  rw [raw_of_ordered _ (rearrange_ordered _),overlap,rearrange_branch,rearrange_branch]
  rfl

end Borrowing
