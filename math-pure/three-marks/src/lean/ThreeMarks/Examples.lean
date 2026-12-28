module

public import ThreeMarks.Depth
public import ThreeMarks.Motion
public import ThreeMarks.Reserves
public import ThreeMarks.Recovery

@[expose] public section
noncomputable section
namespace ThreeMarks


namespace Reader

def exposed (e k : ℕ) := k - clip e k

theorem exposure_zero (e k : ℕ) : exposed e k = 0 ↔ k ≤ e := by
  unfold exposed clip
  omega

def oldTwo := exposed 2 2
def oldThree := exposed 2 2
def newTwo := exposed 2 3
def excess : ℝ := 1/4+1/6-1/3
def filled : ℝ := 3*(1/4+1/12)
def ratio : ℝ := (1 + 2/8)^2

theorem invisible_two : Reader.oldTwo = 0 := by decide
theorem invisible_three : Reader.oldThree = 0 := by decide
theorem seen_eight : Reader.newTwo = 1 := by decide
theorem excess_mass : Reader.excess = 1 / 12 := by norm_num [excess]
theorem no_space : Reader.filled = 1 := by norm_num [filled]
theorem cross_cap : Reader.ratio = 25 / 16 := by norm_num [ratio]

theorem first_clocks :
    inc 1 0 = 1 ∧ inc 2 0 = 1 ∧ inc 1 1 = 0 ∧ inc 2 1 = 1 := by decide

theorem rulers_original : (4:ℤ) ∣ 36 ∧ (9:ℤ) ∣ 36 ∧ ¬(8:ℤ) ∣ 36 := by decide
theorem rulers_changed : (8:ℤ) ∣ 72 ∧ (9:ℤ) ∣ 72 := by decide

theorem ball_congruence : (24:ℤ) ∣ 5*5-1 ∧ 1-(5:ℤ)*5 ≠ 0 := by decide

end Reader
end ThreeMarks
