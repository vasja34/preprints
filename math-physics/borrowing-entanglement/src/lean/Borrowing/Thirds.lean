module

public import Borrowing.ShellLags

@[expose] public section

/-! Tripling splits each dyadic shell after the first into two equal halves. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {j k i : ℕ}

theorem lower_half (hi : i ∈ Ico (2^(j+1)) (3*2^j)) :
    i ∈ treeLevel 2 (j+2) ∧ i/3 ∈ treeLevel 2 j := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  constructor
  · apply mem_Ico.mpr
    simp only [pow_succ] at *
    omega
  cases j with
  | zero => simp [treeLevel]; norm_num at hb; omega
  | succ j =>
    apply mem_Ico.mpr
    simp only [pow_succ] at *
    omega

theorem upper_half (hi : i ∈ Ico (3*2^j) (2^(j+2))) :
    i ∈ treeLevel 2 (j+2) ∧ i/3 ∈ treeLevel 2 (j+1) := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  simp only [treeLevel,mem_Ico,pow_succ] at *
  omega

theorem binary_level (j : ℕ) : (treeLevel 2 (j+1)).card = 2^j := by
  simp [level_size (by decide : 1 < 2)]

theorem lower_total (z : ℕ → ℝ) (h0 : z 0 = 0) (j : ℕ) :
    ∑ i ∈ Ico (2^(j+1)) (3*2^j), levelList 2 z i * levelList 2 z (i/3) =
      z j * z (j+2) := by
  have he (i) (hi : i ∈ Ico (2^(j+1)) (3*2^j)) :
      levelList 2 z i * levelList 2 z (i/3) =
      (z (j+2)/√(treeLevel 2 (j+2)).card)*(z j/√(treeLevel 2 j).card) := by
    rw [radial_at z (lower_half hi).1,radial_at z (lower_half hi).2]
  rw [sum_congr rfl he,sum_const,Nat.card_Ico,nsmul_eq_mul,
    show 3*2^j-2^(j+1)=2^j by rw [pow_succ]; omega,binary_level]
  cases j with
  | zero => simp [h0]
  | succ j =>
    rw [binary_level,pow_succ (2:ℕ) (j+1),pow_succ (2:ℕ) j]
    push_cast
    rw [sqrt_mul (by positivity),sqrt_mul (by positivity)]
    field_simp
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
    ring

theorem upper_total (z : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Ico (3*2^j) (2^(j+2)), levelList 2 z i * levelList 2 z (i/3) =
      z (j+1)*z (j+2)/√2 := by
  have he (i) (hi : i ∈ Ico (3*2^j) (2^(j+2))) :
      levelList 2 z i * levelList 2 z (i/3) =
      (z (j+2)/√(treeLevel 2 (j+2)).card)*(z (j+1)/√(treeLevel 2 (j+1)).card) := by
    rw [radial_at z (upper_half hi).1,radial_at z (upper_half hi).2]
  rw [sum_congr rfl he,sum_const,Nat.card_Ico,nsmul_eq_mul,
    show 2^(j+2)-3*2^j=2^j by simp only [pow_succ]; omega,binary_level,binary_level,
    pow_succ (2:ℕ) j]
  push_cast
  rw [sqrt_mul (by positivity)]
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

theorem third_level (z : ℕ → ℝ) (h0 : z 0 = 0) (j : ℕ) :
    ∑ i ∈ treeLevel 2 (j+2), levelList 2 z i * levelList 2 z (i/3) =
      z j*z (j+2)+z (j+1)*z (j+2)/√2 := by
  have h1 : 2^(j+1) ≤ 3*2^j := by rw [pow_succ]; omega
  have h2 : 3*2^j ≤ 2^(j+2) := by simp only [pow_succ]; omega
  rw [treeLevel,← sum_Ico_consecutive _ h1 h2,lower_total _ h0,upper_total]

theorem third_first (z : ℕ → ℝ) (h0 : z 0 = 0) :
    ∑ i ∈ treeLevel 2 1, levelList 2 z i * levelList 2 z (i/3) = 0 := by
  apply sum_eq_zero
  intro i hi
  have h : i < 2 := by simpa using level_range (by decide : 1 < 2) hi
  rw [Nat.div_eq_of_lt (by omega : i < 3),radial_root,h0,mul_zero]

theorem raw_third (hk : 0 < k) :
    rawCopy 3 (2^k) (extended (shells hk)) =
      (lagTwo k + lagOne k/√2)/√3 := by
  unfold shells
  rw [raw_congr 3 (treeVector_entry _ _ _ _),rawCopy,sum_levels (by decide : 1 < 2),
    radial_root,shell_zero,zero_mul,zero_add]
  cases k with
  | zero => omega
  | succ k =>
    rw [sum_range_succ',third_first _ (shell_zero _),add_zero]
    simp only [third_level _ (shell_zero _),sum_add_distrib]
    rw [lagTwo,lagOne,sum_range_succ _ k,sum_range_succ' _ k,shell_end,
      shell_zero,mul_zero,zero_mul,add_zero,add_zero]
    simp only [div_eq_mul_inv,← sum_mul,Nat.cast_ofNat]

end Borrowing
