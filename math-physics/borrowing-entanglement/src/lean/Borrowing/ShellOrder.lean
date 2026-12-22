module

public import Borrowing.Thirds
public import Borrowing.CopyStability

@[expose] public section

/-! The tail from depth three onward is decreasing. Earlier entries can move far on sorting. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {k j i : ℕ}

def shellValue (k j : ℕ) := shellWave k j / √(treeLevel 2 j).card

theorem shell_value_nonneg (hj : j ≤ k) : 0 ≤ shellValue k j :=
  div_nonneg (shell_nonneg (Nat.le_succ_of_le hj)) (sqrt_nonneg _)

theorem shell_scale_pos (k : ℕ) : 0 < shellScale k := by unfold shellScale; positivity

theorem shell_value_bound (hj : j ≤ k) :
    shellValue k j ≤ j*(shellScale k*shellAngle k) := by
  have hs := shell_scale_pos k
  have ha := shell_angle_pos k
  have hc : 1 ≤ √(treeLevel 2 j).card := one_le_sqrt.mpr
    (by exact_mod_cast size_pos (by decide : 1 < 2) j)
  refine (div_le_self (shell_nonneg (Nat.le_succ_of_le hj)) hc).trans ?_
  unfold shellWave
  exact (mul_le_mul_of_nonneg_left (sin_le (by positivity : 0 ≤ j*shellAngle k)) hs.le).trans_eq
    (by ring)

theorem shell_ratio (hj : 3 ≤ j) (hk : j < k) :
    shellWave k (j+1) ≤ √2 * shellWave k j := by
  have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
  have h2 : 4/3 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have h : (j:ℝ)+1 ≤ √2*j := by nlinarith only [hj',h2]
  have ha := shell_angle_pos k
  have hp : 0 < (j:ℝ)*shellAngle k := mul_pos (by linarith) ha
  have hc := sin_chord hp (v:=((j+1:ℕ):ℝ)*shellAngle k)
    (mul_le_mul_of_nonneg_right (by simp) ha.le) (shell_phase_le (by omega))
  have hs := sin_nonneg_of_nonneg_of_le_pi hp.le (shell_phase_le (by omega))
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h ha.le) hs
  have hu : sin ((j+1:ℕ)*shellAngle k) ≤ √2*sin (j*shellAngle k) := by
    apply le_of_mul_le_mul_right _ hp
    push_cast at hc ⊢
    exact hc.trans (hb.trans_eq (by ring))
  unfold shellWave
  rw [mul_left_comm (√2)]
  exact mul_le_mul_of_nonneg_left hu (shell_scale_pos _).le

theorem shell_step (hj : 3 ≤ j) (hk : j < k) :
    shellValue k (j+1) ≤ shellValue k j := by
  have hc : 0 < ((treeLevel 2 j).card:ℝ) := by exact_mod_cast size_pos (by decide : 1 < 2) j
  have he : children 2 j = 2 := by simp [children,show j ≠ 0 by omega]
  rw [shellValue,shellValue,child_count (by decide : 1 < 2),he,Nat.cast_mul,Nat.cast_ofNat,
    sqrt_mul hc.le]
  field_simp
  linarith only [shell_ratio hj hk]

theorem shell_decreases (hi : 3 ≤ i) (hij : i ≤ j) (hj : j ≤ k) :
    shellValue k j ≤ shellValue k i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (shell_step (hi.trans h) hj).trans (ih (by omega))

theorem depth_ordered (q : ℕ) : Monotone (depth q) := by
  intro i j h
  by_cases hi : i = 0
  · simp [hi,depth]
  rw [depth,depth,ite_eq_right hi,ite_eq_right (by omega : j ≠ 0)]
  exact Nat.succ_le_succ (Nat.log_mono_right h)

/-- Replace positions 0 through 3 by the value on positions 4 through 7. -/
def flattened (k : ℕ) (i : Fin (2^k)) := shellValue k (max 3 (depth 2 i))

theorem flat_depth (hk : 3 ≤ k) (i : Fin (2^k)) : max 3 (depth 2 i) ≤ k :=
  max_le hk (depth_bound (by decide : 1 < 2) i.isLt)

theorem flattened_nonneg (hk : 3 ≤ k) (i : Fin (2^k)) : 0 ≤ flattened k i :=
  shell_value_nonneg (flat_depth hk i)

theorem flattened_order (hk : 3 ≤ k) : Antitone (flattened k) :=
  fun _ j h => shell_decreases (le_max_left _ _) (max_le_max_left _ (depth_ordered 2 h))
    (flat_depth hk j)

end Borrowing
