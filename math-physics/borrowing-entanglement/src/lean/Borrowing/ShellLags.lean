module

public import Borrowing.ShellWave

@[expose] public section

/-! Keep both finite boundary terms when computing lagged products. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {k : ℕ}

def lagOne (k : ℕ) := ∑ j ∈ range k, shellWave k j * shellWave k (j+1)
def lagTwo (k : ℕ) := ∑ j ∈ range k, shellWave k j * shellWave k (j+2)

theorem first_lag (hk : 0 < k) : lagOne k = cos (shellAngle k) := by
  let z := shellWave k
  have he : ∑ j ∈ range k, z (j+1) * z (j+2) = lagOne k := by
    have h := sum_range_succ' (fun j => shellWave k j * shellWave k (j+1)) k
    rw [sum_range_succ,shell_zero,shell_end,zero_mul,mul_zero,add_zero,add_zero] at h
    exact h.symm
  have hu := shell_unit hk
  rw [sum_range_succ',shell_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hu
  have hr (j : ℕ) : z j*z (j+1)+z (j+1)*z (j+2) = 2*cos (shellAngle k)*z (j+1)^2 := by
    have h : z j+z (j+2) = 2*cos (shellAngle k)*z (j+1) := shell_recurrence _ _
    rw [sq,← mul_assoc,← h,add_mul,mul_comm (z (j+2))]
  have h := sum_congr (s₁:=range k) rfl (fun i _ => hr i)
  rw [sum_add_distrib,he,← mul_sum] at h
  change ∑ j ∈ range k, z (j+1)^2 = 1 at hu
  rw [hu] at h
  change lagOne k + lagOne k = _ at h
  linarith only [h]

theorem second_lag (hk : 0 < k) :
    lagTwo k = 2*cos (shellAngle k)^2 - 1 + shellWave k k ^ 2 := by
  let z := shellWave k
  have hu := shell_unit hk
  rw [sum_range_succ] at hu
  have hr (j : ℕ) : z j^2 + z j*z (j+2) = 2*cos (shellAngle k)*(z j*z (j+1)) := by
    have h : z j+z (j+2) = 2*cos (shellAngle k)*z (j+1) := shell_recurrence _ _
    rw [sq,← mul_add,h]
    ring
  have h := sum_congr (s₁:=range k) rfl (fun i _ => hr i)
  rw [sum_add_distrib,← mul_sum] at h
  change (∑ j ∈ range k, shellWave k j^2) + lagTwo k = 2*cos (shellAngle k)*lagOne k at h
  rw [first_lag hk] at h
  linarith only [hu,h]

theorem raw_double (hk : 0 < k) :
    rawCopy 2 (2^k) (extended (shells hk)) = cos (shellAngle k) := by
  unfold shells
  rw [treeVector_raw,treeForm,shell_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  have he (j : ℕ) : √(children 2 j) * shellWave k j * shellWave k (j+1) =
      √2 * (shellWave k j * shellWave k (j+1)) := by
    by_cases h : j = 0
    · simp [h,shell_zero]
    simp [children,h,mul_assoc]
  simp only [he,← mul_sum]
  change √2 * lagOne k / √2 = _
  rw [first_lag hk]
  field_simp

theorem double_distance (hk : 0 < k) : copyError (shells hk) 2 ≤ shellAngle k := by
  have h := raw_le_overlap (shells hk) 2
  rw [raw_double hk] at h
  have he := overlap_cost (shells hk) (purePair 2) (uniform 2)
  have ha := cos_remainder (shellAngle k)
  have hb := (neg_le_abs _).trans ha
  unfold copyError
  apply le_of_sq_le_sq _ (shell_angle_pos _).le
  linarith only [hb,h,he]

end Borrowing
