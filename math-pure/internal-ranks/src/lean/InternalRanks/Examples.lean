module

public import InternalRanks.Columns
public import InternalRanks.Chart
public import InternalRanks.Decoder
public import InternalRanks.Support
public import InternalRanks.Scales

@[expose] public section
noncomputable section
namespace InternalRanks


namespace Reader

def left : ℕ := 6*(1+6+4*2)
def right : ℕ := 1+2^8+1
def witness : ℝ := payoff (4/7) 9 3 2 3
def price : ℝ := 4*witness/(1+9-4/7)
def cost : ℝ := (4+4-2*3)*2
def old : ℝ := 2*((6-4)+(6-4))

theorem right_count : right = 258 := by decide
theorem left_count : left = 90 := by decide
theorem split_left : left/2 = 45 := by decide
theorem split_right : right/2 = 129 := by decide
theorem reversal : witness = 2 / 7 := by norm_num [witness,payoff]
theorem floor : price = 4 / 33 := by norm_num [price,reversal]
theorem aligned : cost = 4 := by norm_num [cost]
theorem direct : old = 8 := by norm_num [old]
theorem saving : cost+cost = old := by norm_num [direct,aligned]
theorem size : (4:ℕ)^(2*2-1) = 64 := by decide
theorem halved : price / cost = 1/33 := by norm_num [floor,aligned]
theorem separation : left < right := by decide

end Reader
end InternalRanks
