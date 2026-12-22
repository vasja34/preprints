module

public import Borrowing.ShellOrder

@[expose] public section

/-! A finite bound on the change in the third-copy overlap after sorting. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {k : ℕ}

theorem flat_cell (hk : 3 ≤ k) (i : ℕ) :
    (shellValue k (depth 2 i) - shellValue k (max 3 (depth 2 i)))^2 ≤
      if i < 4 then (3*(shellScale k*shellAngle k))^2 else 0 := by
  by_cases hd : 3 ≤ depth 2 i
  · rw [max_eq_right hd,sub_self]
    split <;> simp [sq_nonneg]
  have hi : i < 4 := by
    by_contra h
    have h1 : 2 ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by decide) (not_lt.mp h)
    simp only [depth,ite_eq_right (by omega : i ≠ 0)] at hd
    omega
  rw [ite_eq_left hi,max_eq_left (le_of_not_ge hd)]
  have ha := shell_angle_pos k
  have hs := shell_scale_pos k
  have h0 := shell_value_nonneg (le_trans (le_of_not_ge hd) hk)
  have h3 := shell_value_nonneg hk
  have hu := shell_value_bound hk
  norm_num at hu
  have h1 := (shell_value_bound (le_trans (le_of_not_ge hd) hk)).trans
    (mul_le_mul_of_nonneg_right (show (depth 2 i:ℝ) ≤ 3 by exact_mod_cast le_of_not_ge hd)
      (mul_pos hs ha).le)
  exact sq_le_sq.mpr ((abs_le.mpr ⟨by linarith,by linarith⟩).trans (le_abs_self _))

theorem flat_length (hk : 3 ≤ k) (hp : 0 < k) :
    lengthOf (fun i => shells hp i - flattened k i) ≤ 6*(shellScale k*shellAngle k) := by
  have ha := shell_angle_pos k
  have hs := shell_scale_pos k
  let b := 3*(shellScale k*shellAngle k)
  let f := fun i => (shellValue k (depth 2 i) - shellValue k (max 3 (depth 2 i)))^2
  have he : ∑ i ∈ range (2^k), (if i < 4 then b^2 else 0) = 4*b^2 := by
    have hn : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)
    rw [← sum_range_add_sum_Ico _ hn]
    have hz : ∑ i ∈ Ico 4 (2^k), (if i < 4 then b^2 else 0) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)
    rw [hz,add_zero]
    norm_num [sum_range_succ]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [length_sq]
  change ∑ i : Fin (2^k), f i ≤ _
  rw [Fin.sum_univ_eq_sum_range f]
  refine (sum_le_sum (s:=range (2^k)) fun i _ => flat_cell hk i).trans ?_
  rw [he]
  dsimp [b]
  exact le_of_eq (by ring)

theorem sorted_third (hk : 3 ≤ k) (hp : 0 < k) :
    |overlap (shells hp) (purePair 3) (uniform 3) -
      (lagTwo k + lagOne k / √2) / √3| ≤ 24*(shellScale k*shellAngle k) := by
  have h := copy_deficit (shells hp) 3 (flattened_nonneg hk) (flattened_order hk)
  rw [raw_third hp] at h
  linarith only [h,flat_length hk hp]

end Borrowing
