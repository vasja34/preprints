module

public import Borrowing.RawCopies

@[expose] public section

/-! A nearly decreasing list can be tested in its original order. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ}

theorem pad_length (u v : Catalyst n) (q : ℕ) [NeZero q] :
    lengthOf (fun i => pad u q i - pad v q i) = lengthOf (fun i => u i - v i) := by
  have he (i) : pad u q i - pad v q i = extended (fun j => u j - v j) i := by
    unfold pad extended
    split <;> simp
  simp only [lengthOf,he]
  rw [extended_sum _ (fun t => t^2) (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne q)))]
  simp

theorem uniform_length (u v : Catalyst n) (q : ℕ) [NeZero q] :
    lengthOf (fun i => product u (uniform q) i - product v (uniform q) i) =
      lengthOf (fun i => u i - v i) := by
  unfold lengthOf
  rw [← Equiv.sum_comp finProdFinEquiv _,Fintype.sum_prod_type]
  simp only [product,Equiv.symm_apply_apply,← sub_mul,mul_pow,sq_sqrt ((uniform q).nonneg _),
    ← mul_sum,(uniform q).unit,mul_one]

theorem unit_pad (u : Catalyst n) (q : ℕ) [NeZero q] : lengthOf (pad u q) = 1 := by
  unfold lengthOf pad
  rw [extended_sum _ (fun t => t^2) (Nat.le_mul_of_pos_right n
    (Nat.pos_of_ne_zero (NeZero.ne q))),u.unit]
  simp

theorem unit_product (u : Catalyst n) {m : ℕ} (p : Spectrum m) :
    lengthOf (product u p) = 1 := by
  unfold lengthOf
  rw [← sum_sorted _ (fun t => t^2), ← branch, branch_unit,sqrt_one]

theorem raw_lipschitz (u v : Catalyst n) (q : ℕ) [NeZero q] :
    |rawCopy q n (extended u) - rawCopy q n (extended v)| ≤
      2*lengthOf (fun i => u i - v i) := by
  have h := length_cauchy (fun i => pad u q i - pad v q i) (product u (uniform q))
  have g := length_cauchy (pad v q) (fun i => product u (uniform q) i - product v (uniform q) i)
  simp only [pad_length,unit_product,sub_mul,sum_sub_distrib,mul_one] at h
  simp only [uniform_length,unit_pad,mul_sub,sum_sub_distrib,one_mul] at g
  rw [raw_copy_sum,raw_copy_sum]
  exact (abs_sub_le _ _ _).trans ((add_le_add h g).trans_eq (two_mul _).symm)

theorem rearrange_close (w : Catalyst n) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hs : Antitone v) :
    lengthOf (fun i => rearrange w i - w i) ≤ 2*lengthOf (fun i => w i - v i) := by
  have he : sorted v = v :=
    ordered_ext (Tuple.antitone_sortDesc _) hs (sum_sorted v)
  have hb := sorting_contraction w.nonneg hv
  rw [he] at hb
  have h : lengthOf (fun i => rearrange w i - v i) ≤ lengthOf (fun i => w i - v i) :=
    sqrt_le_sqrt hb
  have h1 := length_sub (fun i => rearrange w i - v i) (fun i => w i - v i)
  simp only [sub_sub_sub_cancel_right] at h1
  exact h1.trans ((add_le_add_left h _).trans_eq (two_mul _).symm)

theorem copy_deficit (w : Catalyst n) (q : ℕ) [NeZero q] {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hs : Antitone v) :
    |overlap w (purePair q) (uniform q) - rawCopy q n (extended w)| ≤
      4*lengthOf (fun i => w i - v i) := by
  rw [← raw_rearranged]
  refine (raw_lipschitz _ _ _).trans ?_
  linarith only [rearrange_close w hv hs]

end Borrowing
