module

public import FieldView.Windows
public import FieldView.Six
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Reader calculations, including a nonempty instance of the common
measurement. The four scores are listed from largest to smallest. -/
namespace FieldView
noncomputable section

def cards (i : ℕ) : ℝ :=
  if i = 0 then 4 else if i = 1 then 0 else if i = 2 then -1 else -3

def firstRow (i : ℕ) : ℝ := i/8
def otherRows (i : ℕ) : ℝ := if i ≤ 2 then 0 else ((i:ℝ)-2)/4

theorem card_reports : Reports 4 (grid 4) firstRow otherRows := by
  refine ⟨grid_tail (by decide),⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · norm_num [firstRow]
  · norm_num [firstRow]
  · intro i hi; interval_cases i <;> norm_num [jump,firstRow]
  · norm_num [otherRows]
  · norm_num [otherRows]
  all_goals intro i hi
  all_goals interval_cases i <;> norm_num [jump,grid,firstRow,otherRows]

theorem card_mark : GraphData 4 (grid 4) firstRow otherRows 4 1 (1/2) := by
  refine ⟨by norm_num,by norm_num,by norm_num,1,1,0,by norm_num,?_⟩
  intro i hi
  interval_cases i <;> norm_num [grid,firstRow,otherRows]

theorem card_gaps :
    gaps cards 1 = 4 ∧ gaps cards 2 = 1 ∧ gaps cards 3 = 2 := by
  norm_num [gaps,cards]

theorem hand_area : area 4 (gaps cards) (grid 4) firstRow otherRows = 1 := by
  norm_num [area,Finset.sum_range_succ,firstRow,otherRows,grid,gaps,cards]

theorem card_solution :
    (∃ x y, Feasible 4 (grid 4) x y ∧
      charge 4 (gaps cards) firstRow x + charge 4 (gaps cards) otherRows y = 1) ∧
    ∀ x y, Feasible 4 (grid 4) x y →
       1 ≤ charge 4 (gaps cards) firstRow x + charge 4 (gaps cards) otherRows y := by
  have h : ∀ i < 4, 0 ≤ gaps cards i := by
    intro i hi
    interval_cases i <;> norm_num [gaps,cards]
  have t := best_repair card_reports h
  rwa [hand_area] at t

theorem card_shape :
    centered 4 cards (grid 4) (1/4) = 1 ∧
    centered 4 cards (grid 4) (1/2) = 1 ∧
    centered 4 cards (grid 4) (3/4) = 3/4 := by
  have h := cross cards card_reports.mass card_mark
  rw [hand_area] at h
  norm_num [normalized] at h
  refine ⟨?_,h.symm,?_⟩ <;>
    norm_num [centered, moment,Finset.sum_range_succ,jump,grid,cards,min_def]

theorem card_prices :
    normalized 4 (1/4) (4/3) = 1 ∧ normalized 4 (1/2) 1 = 1 ∧
    normalized 4 (3/4) 1 = 3/4 := by
  norm_num [normalized]

theorem hand_depth :
    2*(1-(1:ℝ)/2) = 1 ∧ 2*(1-(0:ℝ)/2) = 2 ∧ 2*(1-(1:ℝ)/3) = 4/3 := by
  norm_num

theorem hand_conflict : 9*(1:ℝ) < 6*2 ∧ 9*((4:ℝ)/3) = 6*2 := by norm_num

theorem hand_sign : (1-(1:ℝ)/2)/4 = 1/8 ∧ (1+(1:ℝ)/2)/4 = 3/8 := by norm_num

theorem hand_reverse : 4*((3:ℝ)/4-1) = -1 ∧ 4*(0-(3:ℝ)/4) = -3 := by norm_num

theorem hand_homology :
    (4:ℝ)*2/4*((3/2-1)+(2-1)) = 3 ∧ min 2 (1:ℕ) + min 2 2 = 3 := by norm_num

theorem collision :
    ((1:ℝ)/2-1)^2 = ((3:ℝ)/2-1)^2 ∧ (1:ℝ)/2 ≠ 3/2 := by norm_num

theorem loop_effect :
    (3:ℝ)/2-4/3 = 1/6 ∧ ((3:ℝ)/2-4/3)/2 = 1/12 := by norm_num

end
end FieldView
