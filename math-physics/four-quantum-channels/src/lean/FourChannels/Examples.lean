module

public import FourChannels.Boundaries

@[expose] public section
noncomputable section

/-! Exact checkpoints used in the reader experiments. -/

namespace FourChannels.Examples
open Kind

/-- Three chances to stay, one to flip. -/
def biased : Table Bit := mix (standard Bit identity) coin

theorem biased_channel : Channel biased := mix_channel (standard_channel _) coin_channel

def start : Quad Box := .diag (1,0,1) (0,0,0)
def later : Quad Box := .diag (1,1,0) (0,0,1)

theorem tick_pair : start.map bitShift = later := by decide

theorem diagonal_flip (a i : Bit) : biased (.diag a i) = if a = i then 3/4 else 1/4 := by
  simp only [biased,mix,coin_formula,standard,Quad.diag,balanced]
  split_ifs <;> norm_num <;> grind

theorem early_value : cube biased start = 3/64 := by
  change biased (.diag 1 0) * biased (.diag 0 0) * biased (.diag 1 0) = _
  rw [diagonal_flip,diagonal_flip]
  norm_num

theorem late_value : cube biased (start.map bitShift) = 1/64 := by
  rw [tick_pair]
  change biased (.diag 1 0) * biased (.diag 1 0) * biased (.diag 0 1) = _
  rw [diagonal_flip,diagonal_flip]
  norm_num

theorem bias_rejected : ¬ Listed biased := by
  intro e
  have h := (cyclic_iff_four (le_refl 2) biased_channel).mpr e
  have v := tick_cube.mp (Covariant.exact h) start
  rw [early_value,late_value] at v
  norm_num at v

theorem tied_answers :
    coin (.const 0) = standard Bit mixed (.const 0) ∧
    coin ⟨0,1,0,0⟩ = standard Bit mixed ⟨0,1,0,0⟩ ∧
    follow 0 1 coin = mixed ∧ ¬ Listed coin := by
  refine ⟨?_,?_,?_,coin_not_listed⟩ <;>
    norm_num [follow,coin_formula,standard,Quad.const,Quad.diag,balanced,Bit]

theorem seven_addresses : (addresses (0 : Bit)).card = 7 := by
  have h := count_addresses (0 : Bit)
  norm_num [Bit] at h
  omega

theorem larger_table : (addresses (0 : Fin 3)).card = 39 := by
  have h := count_addresses (0 : Fin 3)
  norm_num at h
  omega

theorem tick_count : (checks 2).length = 4096 := by rw [comparisons]; decide

theorem column_at_six : row (0 : Fin 3) 1 (2,0) = (0,0) := by decide

theorem adjacent_fixed : row (0 : Fin 3) 1 (2,1) = (2,1) := by decide

theorem common_choice :
    shared Bit 2 ⟨![0,0],![1,1],![0,0],![1,1]⟩ = 1/2 ∧
    power (partialDephase Bit) 2 ⟨![0,0],![1,1],![0,0],![1,1]⟩ = 1/4 := by
  have h : (![0,0] : Word Bit 2) ≠ ![1,1] := by decide
  constructor
  · simp [shared,partialDephase,mix,standard,h]
  · rw [power,Fin.prod_univ_two]
    norm_num [partialDephase,mix,standard,Quad.map]

end FourChannels.Examples
