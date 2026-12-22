module

public import Borrowing.MatchLoop
public import Borrowing.Split
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The four products in the worked example. -/
noncomputable section
namespace Borrowing
open Real Finset

theorem sorted_four {a b c d : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) :
    Antitone (![a,b,c,d] : Fin 4 → ℝ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num <;> linarith

theorem four_products (w : Catalyst 2) (p : Spectrum 2)
    (hw : w 1 ≤ w 0) (hp : p 1 ≤ p 0) :
    branch w p = ![w 0*√(p 0),max (w 0*√(p 1)) (w 1*√(p 0)),
      min (w 0*√(p 1)) (w 1*√(p 0)),w 1*√(p 1)] := by
  have hh := sqrt_le_sqrt hp
  apply ordered_ext (branch_ordered _ _) (sorted_four
    (max_le (mul_le_mul_of_nonneg_left hh (w.nonneg _))
      (mul_le_mul_of_nonneg_right hw (sqrt_nonneg _))) min_le_max
    (le_min (mul_le_mul_of_nonneg_right hw (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hh (w.nonneg _))))
  intro f
  rw [sum_branch,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  change _ = ∑ i : Fin 4, f (![_,_,_,_] i)
  rcases le_total (w 0*√(p 1)) (w 1*√(p 0)) with h|h
  · rw [max_eq_right h,min_eq_left h]
    simp [Fin.sum_univ_succ]
    ring
  rw [max_eq_left h,min_eq_right h]
  simp [Fin.sum_univ_succ]
  ring

theorem four_overlap (w : Catalyst 2) (p : Spectrum 2)
    (hw : w 1 ≤ w 0) (hp : p 1 ≤ p 0) :
    overlap w (purePair 2) p = w 0*(w 0*√(p 0)) +
      w 1*max (w 0*√(p 1)) (w 1*√(p 0)) := by
  rw [overlap,four_products _ p hw hp,
    four_products _ (purePair 2) hw (by norm_num [purePair])]
  change ∑ i : Fin 4, _ = _
  simp [Fin.sum_univ_succ,purePair,max_eq_right (w.nonneg 1),min_eq_left (w.nonneg 1)]

theorem same_branch (w : Catalyst 2) (p : Spectrum 2)
    (hw : w 1 ≤ w 0) (hp : p 1 ≤ p 0) (hb : w 0*√(p 1) ≤ w 1*√(p 0)) :
    overlap w (purePair 2) p = √(p 0) := by
  have hu := w.unit
  rw [Fin.sum_univ_two] at hu
  rw [four_overlap w p hw hp,max_eq_right hb]
  linear_combination √(p 0)*hu

theorem same_position (w : Catalyst 2) (p : Spectrum 2)
    (hw : w 1 ≤ w 0) (hp : p 1 ≤ p 0) (hb : w 1*√(p 0) ≤ w 0*√(p 1)) :
    overlap w (purePair 2) p = w 0*(w 0*√(p 0)+w 1*√(p 1)) := by
  rw [four_overlap w p hw hp,max_eq_left hb]
  ring

def handList : Catalyst 2 :=
  ⟨![4/5,3/5],by intro i; fin_cases i <;> norm_num,by norm_num [Fin.sum_univ_two]⟩

def threeQuarters : Spectrum 2 :=
  ⟨![3/4,1/4],by intro i; fin_cases i <;> norm_num,by norm_num [Fin.sum_univ_two]⟩

theorem quarter_roots : √(threeQuarters 0) = √3/2 ∧ √(threeQuarters 1) = 1/2 := by
  have h : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]
  norm_num [threeQuarters,sqrt_div (by norm_num : (0:ℝ) ≤ 3),
    sqrt_div (by norm_num : (0:ℝ) ≤ 1),h]

end Borrowing
