module

public import BrownianNeighbours.Walk
public import BrownianNeighbours.Cards

@[expose] public section
noncomputable section
namespace BrownianNeighbours


namespace Reader

def demand : ℝ := (0.278062+0.445913+0.194151)/2
def available : ℝ := 0.090078+0.206989+0.003311+0.153740
def gap : ℝ := demand - available
def narrow : ℝ := 0.045111+0.227953+0.011075+0.174077
def wide : ℝ := 0.179012+0.168505+0.000113+0.117690
def uncut : ℝ := 0.250000+0.028062+0.195913

theorem demand_value : Reader.demand = 459063 / 1000000 := by norm_num [demand]
theorem available_value : Reader.available = 454118 / 1000000 := by norm_num [available]
theorem gap_value : Reader.gap = 4945 / 1000000 := by norm_num [gap,demand,available]
theorem narrow_value : Reader.narrow = 458216 / 1000000 := by norm_num [narrow]
theorem wide_value : Reader.wide = 465320 / 1000000 := by norm_num [wide]
theorem uncut_value : Reader.uncut = 473975 / 1000000 := by norm_num [uncut]

theorem test_outcomes : available < narrow ∧ narrow < demand ∧ demand < wide ∧ wide < uncut := by
  norm_num [available_value,narrow_value,wide_value,demand_value,uncut_value]

theorem decimal_robust {x y : ℝ}
    (e : |x-demand| ≤ 3/4000000) (f : |y-available| ≤ 4/2000000) : 0.0049 < x-y := by
  linarith [(abs_le.mp e).1,(abs_le.mp f).2,available_value,demand_value]

def arch (x : ℝ) := x * (1-x)
theorem first_walk : [level arch 4 0 0.30,level arch 4 1 0.30,level arch 4 2 0.30,
    level arch 4 3 0.30,level arch 4 4 0.30] = [0,1,1,1,0] := by
  norm_num [level,arch]

theorem changed_walk : [level arch 4 0 0.10,level arch 4 1 0.10,level arch 4 2 0.10,
    level arch 4 3 0.10,level arch 4 4 0.10] = [0,0,1,0,0] := by
  norm_num [level,arch]

theorem impossible {H : ℝ → ℝ} (f : admissible H) (v : ℝ) (a : level H 4 0 v = 0) :
    level H 4 1 v ≠ 2 := by
  have b := one_jump f (n:=4) (j:=0) (by norm_num) le_rfl (by norm_num) v
  rw [zero_add,a,sub_zero] at b
  intro q
  norm_num [q] at b

end Reader
end BrownianNeighbours
