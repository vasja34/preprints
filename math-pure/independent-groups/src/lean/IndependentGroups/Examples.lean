module

public import IndependentGroups.Parity
public import IndependentGroups.Price
public import IndependentGroups.Stability
public import IndependentGroups.Energy
public import IndependentGroups.Information

@[expose] public section
noncomputable section
namespace IndependentGroups


namespace Reader

def miss : ℝ := 1/4 * (1-1/4)
def triples : ℝ := (4/3)*(1/4+3*miss)
def fullGroup : ℝ := 1/4+4*miss
def gap : ℝ := triples-fullGroup
def independent : ℝ := 1-(1-1/4)^4
def endPrice : ℝ := perfect 4 (1/4)

theorem missing : Reader.miss = 3 / 16 := by norm_num [miss]
theorem discounted : Reader.triples = 13 / 12 := by norm_num [triples,miss]
theorem total : Reader.fullGroup = 1 := by norm_num [fullGroup,miss]
theorem extra : Reader.gap = 1 / 12 := by norm_num [gap,discounted,total]
theorem four_independent : Reader.independent = 175 / 256 := by norm_num [independent]
theorem finish : Reader.endPrice = 1 / 4 := by norm_num [endPrice,perfect]

theorem every_deletion : ∀ a b c : Bool,
    fourth (fourth a b c) b c = a ∧ fourth a (fourth a b c) c = b ∧
    fourth a b (fourth a b c) = c :=
  fun a b c => ⟨recover_first a b c, recover_second a b c, recover_third a b c⟩

theorem one_coordinate : ∀ i : Fin 7,
    (rows.filter fun x => form i x).length = 4 := by decide

theorem empty_row : fourth false false false = false := by decide

end Reader
end IndependentGroups
