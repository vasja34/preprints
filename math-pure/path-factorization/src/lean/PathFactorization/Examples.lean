module

public import PathFactorization.Edges

/-! Small exact calculations for the reader. No measured rank is sampled. -/
@[expose] public section
noncomputable section
namespace PathFactorization
namespace Reader

def time (r : ℝ) := r-1
def lifetime (r : ℝ) := time r - 1

theorem pair_time : time 2 = 1 := by norm_num [time]

theorem parity : lifetime 2 = 0 := by norm_num [lifetime,time]

theorem independent_bits : lifetime 3 = 1 := by norm_num [lifetime,time]

theorem delay {b R : ℝ} (lo : 4/3 < R-1) (gap : 1/(10:ℝ)^27 < b-(R-1)) (hi : b ≤ 5/3) :
    1/3 < lifetime R ∧ lifetime R + 1/(10:ℝ)^27 < b-1 ∧ b-1 ≤ 2/3 := by
  unfold lifetime time
  exact ⟨by linarith,by linarith,by linarith⟩

theorem scale : Mask.eta = 1/128 := rfl

theorem high_margin : -(4/25:ℝ) + (18/25)*(21/50)*(29/50)/(27/25) = 3/1250 := by
  norm_num

theorem low_margin : (18/25:ℝ)/(3/2) * ((2/25)*(7/2)-1/4) / 128 = 9/80000 := by
  norm_num

theorem norm_margin :
    2*Mask.step*(1/10000)-8*Mask.step^2 > Mask.saving := by
  norm_num [Mask.step,Mask.saving]

theorem time_margin : 1/(10:ℝ)^27 < (Mask.saving/30720)^2 := by
  norm_num [Mask.saving]

theorem accept_near : (9/8:ℝ) < 2*(3/4-1/8) := by norm_num

theorem reject_far : 2*((1/4:ℝ)+1/8) < 7/8 := by norm_num

theorem single_height : height 1 1 ≤ 128 := by
  have hh := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  have hq : margin 1 ≤ 2 := by
    rw [margin,Real.sqrt_le_iff]
    norm_num
    linarith
  unfold height
  linarith

theorem signed_probe {a : ℝ} (ha : 128 ≤ a) (hb : a ≤ 132) :
    0 < threshold a 1 ∧ threshold a 1 < 128 := by
  unfold threshold
  constructor <;> linarith

end Reader
end PathFactorization
