module

public import FiniteMarks.Limits
public import FiniteMarks.Decision

@[expose] public section
noncomputable section
namespace FiniteMarks

namespace Reader

def total : ℝ := (8+4+2+1+1) / 32

theorem both : total = 1 / 2 := by norm_num [total]

theorem tail : (∑' i : ℕ, (1 / 2 : ℝ)^i / 64) = 1 / 32 := by
  rw [tsum_div_const, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem common_prefix : (1/2 + (1/2)*(1/8) : ℝ) + 1/16 = 5/8 := by norm_num

theorem changed : (2/3 : ℝ) * (1/2) = 1/3 := by norm_num

def piece : ℝ := 1 / (2:ℝ)^(2+1+3:ℕ)

theorem weight : piece = 1 / 64 := by norm_num [piece]

def localLength : ℝ := (2:ℝ)^(2*(2+1+3):ℕ) * piece * (1/2)

theorem insert : localLength = 32 := by norm_num [localLength,weight]

def saved : ℝ := (3/4) * localLength

theorem retain : saved = 24 := by norm_num [saved,insert]

def low : ℝ := (3/4) * (4096 * (piece/2) * (1/2))

theorem small : low = 12 := by norm_num [low,weight]

theorem restore : (3/4) * (8192 * (piece/2) * (1/2)) = saved := by
  norm_num [retain,weight]

def misses : ℝ := (1 - 3/4)^3

theorem attempts : misses = 1 / 64 := by norm_num [misses]

theorem price : (1:ℝ)/(3/4) = 4/3 := by norm_num

theorem diagonal : capped 8 (1/256) = 1/32 := by norm_num [capped]

theorem faster : capped 16 (1/256) = 1/16 := by norm_num [capped]

end Reader

end FiniteMarks
