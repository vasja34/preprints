module

public import TwoCopies.Sectors
public import TwoCopies.Heights
public import TwoCopies.Bias
public import TwoCopies.Shift
public import TwoCopies.Bounds

@[expose] public section
noncomputable section
namespace TwoCopies


namespace Reader

def tensor : ℝ := 6*((1/6)^2/7)
def joined : ℝ := 6*(1/6)^2
def gap : ℝ := joined - tensor
def third : ℝ := 42*(1/42)^3
def shared : ℝ := 6*(1/6)^3
def top : ℝ := 1 - 2*(1/2)^2/4

theorem rational : tensor = 1 / 42 := by norm_num [tensor]
theorem common : joined = 1 / 6 := by norm_num [joined]
theorem excess : gap = 1 / 7 := by norm_num [gap,rational,common]
theorem triple : third = 1 / 1764 := by norm_num [third]
theorem repeated : shared = 1 / 36 := by norm_num [shared]
theorem coin : top = 7 / 8 := by norm_num [top]

theorem span_rational : 1-tensor/4 = 167/168 := by norm_num [rational]
theorem span_shared : 1-joined/4 = 23/24 := by norm_num [common]
theorem seven : joined = 7*tensor := by norm_num [common,rational]
theorem residual : joined - 0 = 1/6 := by norm_num [common]
theorem two_coins : 2*(1/2:ℝ)^2 = 1/2 := by norm_num
theorem all_equal (n : ℕ) (p : 0 < n) (d : ℝ) (h : d ≠ 0) :
    d*(1/d)^n = (1/d)^(n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  simp only [pow_succ, Nat.succ_sub_one]
  field_simp

end Reader
end TwoCopies
