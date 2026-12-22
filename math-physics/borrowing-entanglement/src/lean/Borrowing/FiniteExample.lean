module

public import Borrowing.FourSlots

@[expose] public section

/-! The universal sine list is not a finite optimizer. -/
noncomputable section
namespace Borrowing
open Real Finset

def turnList : Catalyst 2 :=
  ⟨![cos (π/12),sin (π/12)],by
    intro i
    fin_cases i
    · exact (cos_pos_of_mem_Ioo (x:=π/12) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩).le
    · exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]),by
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [add_comm,sin_sq_add_cos_sq]⟩

theorem sine_two : sine 2 0 = 1 ∧ sine 2 1 = 0 := by
  have h : sine 2 1 = 0 := sine_final (by decide) _ rfl
  have he := (sine 2).unit
  rw [Fin.sum_univ_two,h] at he
  exact ⟨by nlinarith only [he,(sine 2).nonneg 0],h⟩

theorem three_quarters_order : threeQuarters 1 ≤ threeQuarters 0 := by norm_num [threeQuarters]

theorem sine_value_two : overlap (sine 2) (purePair 2) threeQuarters = √3/2 := by
  rw [same_position _ _ (sine_antitone (by decide) (by decide : (0:Fin 2) ≤ 1))
    three_quarters_order,sine_two.1,sine_two.2,quarter_roots.1]
  · ring
  rw [sine_two.2,sine_two.1,zero_mul,one_mul]
  exact sqrt_nonneg _

theorem turn_inequality : √3*turnList 1 < turnList 0 := by
  have h := cos_pos_of_mem_Ioo (x:=π/12+π/3) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  rw [cos_add,cos_pi_div_three,sin_pi_div_three] at h
  change √3*sin (π/12) < cos (π/12)
  linarith only [h]

theorem turn_score : overlap turnList (purePair 2) threeQuarters = (2+√3)/4 := by
  have h3 : (1:ℝ) ≤ √3 := one_le_sqrt.mpr (by norm_num)
  have hw := (le_mul_of_one_le_left (turnList.nonneg 1) h3).trans turn_inequality.le
  have hb : turnList 1*√(threeQuarters 0) ≤ turnList 0*√(threeQuarters 1) := by
    rw [quarter_roots.1,quarter_roots.2]; linarith only [turn_inequality]
  rw [same_position _ _ hw three_quarters_order hb,quarter_roots.1,quarter_roots.2]
  have h := cos_two_mul (π/12)
  have g := sin_two_mul (π/12)
  rw [show 2*(π/12) = π/6 by ring,cos_pi_div_six] at h
  rw [show 2*(π/12) = π/6 by ring,sin_pi_div_six] at g
  simp only [turnList,Matrix.cons_val_zero,Matrix.cons_val_one]
  nlinarith only [g,congrArg (fun x => √3*x) h,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem finite_strict :
    best 2 (purePair 2) threeQuarters < cost (sine 2) (purePair 2) threeQuarters := by
  refine (best_le turnList _ _).trans_lt ?_
  have h := overlap_cost turnList (purePair 2) threeQuarters
  have g := overlap_cost (sine 2) (purePair 2) threeQuarters
  rw [sine_value_two] at g
  rw [turn_score] at h
  nlinarith only [g,h,sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    cost_nonneg turnList (purePair 2) threeQuarters,cost_nonneg (sine 2) (purePair 2) threeQuarters]

end Borrowing
