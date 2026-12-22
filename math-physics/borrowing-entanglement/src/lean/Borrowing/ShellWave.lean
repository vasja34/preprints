module

public import Borrowing.LevelMaximum

@[expose] public section

/-! Exact normalization of the sine sequence used on dyadic shells. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {j k : ℕ}

def shellAngle (k : ℕ) := π / ((k:ℝ)+1)
def shellScale (k : ℕ) := √(2/((k:ℝ)+1))
def shellWave (k j : ℕ) := shellScale k * sin (j * shellAngle k)

theorem shell_angle_pos (k : ℕ) : 0 < shellAngle k := by unfold shellAngle; positivity

theorem shell_angle_end (k : ℕ) : (k+1:ℝ)*shellAngle k = π := by
  unfold shellAngle
  field_simp

theorem shell_angle_lt (hk : 0 < k) : shellAngle k < π := by
  have h : 0 < (k:ℝ)*shellAngle k := mul_pos (by exact_mod_cast hk) (shell_angle_pos _)
  linarith only [shell_angle_end k,h]

theorem shell_phase_le (hj : j ≤ k+1) : j*shellAngle k ≤ π := by
  exact (mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ k+1 by exact_mod_cast hj)
    (shell_angle_pos _).le).trans_eq (shell_angle_end _)

theorem shell_nonneg (hj : j ≤ k+1) : 0 ≤ shellWave k j :=
  mul_nonneg (sqrt_nonneg _) (sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (Nat.cast_nonneg _) (shell_angle_pos k).le) (shell_phase_le hj))

theorem shell_zero (k : ℕ) : shellWave k 0 = 0 := by simp [shellWave]

theorem shell_end (k : ℕ) : shellWave k (k+1) = 0 := by
  simp [shellWave,shell_angle_end]

theorem shell_symmetry (k : ℕ) : shellWave k k = shellWave k 1 := by
  have he : (k:ℝ)*shellAngle k = π-shellAngle k := by linarith [shell_angle_end k]
  rw [shellWave,he,sin_pi_sub,shellWave,Nat.cast_one,one_mul]

theorem shell_recurrence (k j : ℕ) :
    shellWave k j + shellWave k (j+2) = 2*cos (shellAngle k)*shellWave k (j+1) := by
  simp only [shellWave,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [show ((j:ℝ)+2)*shellAngle k = ((j:ℝ)+1)*shellAngle k + shellAngle k by ring,
    show (j:ℝ)*shellAngle k = ((j:ℝ)+1)*shellAngle k - shellAngle k by ring,
    sin_add,sin_sub]
  ring

theorem sine_sum_sq (hk : 0 < k) :
    ∑ j ∈ range (k+1), sin (j*shellAngle k)^2 = ((k:ℝ)+1)/2 := by
  let a := shellAngle k
  let f := fun j : ℕ => sin (2*(j*a)-a)
  have he (j : ℕ) : f (j+1) - f j = 2*sin a * (1-2*sin (j*a)^2) := by
    simp only [f,Nat.cast_add,Nat.cast_one]
    rw [show 2*(((j:ℝ)+1)*a)-a = 2*(j*a)+a by ring,sin_add,sin_sub,cos_two_mul',
      cos_sq']
    ring
  have h0 : f (k+1) = f 0 := by
    simp only [f,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,mul_zero,zero_sub,sin_neg]
    rw [show (k+1:ℝ)*a = π from shell_angle_end _,sin_two_pi_sub]
  have h := sum_range_sub f (k+1)
  rw [h0,sub_self] at h
  simp only [he,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mul_one] at h
  have ha : 0 < sin a := sin_pos_of_pos_of_lt_pi (shell_angle_pos _) (shell_angle_lt hk)
  have hv := (mul_eq_zero.mp h).resolve_left (by positivity)
  change ∑ j ∈ range (k+1), sin (j*a)^2 = _
  linarith only [hv]

theorem shell_unit (hk : 0 < k) : ∑ j ∈ range (k+1), shellWave k j ^ 2 = 1 := by
  simp only [shellWave,mul_pow,← mul_sum,sine_sum_sq hk,shellScale,
    sq_sqrt (by positivity : 0 ≤ 2/((k:ℝ)+1))]
  field_simp

def shells (hk : 0 < k) : Catalyst (2^k) :=
  treeVector (by decide : 1 < 2) (shellWave k) (shell_unit hk)
    (fun _ hj => shell_nonneg (Nat.le_succ_of_le hj))

end Borrowing
