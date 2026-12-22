module

public import Borrowing.FiniteExample

@[expose] public section

/-! Primary and changed inputs for the four-product calculation. -/
noncomputable section
namespace Borrowing
open Real Finset

theorem hand_order : handList 1 ≤ handList 0 := by norm_num [handList]

theorem hand_win : handList 0*√(threeQuarters 1) < handList 1*√(threeQuarters 0) := by
  rw [quarter_roots.1,quarter_roots.2]
  norm_num [handList]
  nlinarith [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem hand_sorted :
    branch handList threeQuarters = ![2*√3/5,3*√3/10,2/5,3/10] := by
  rw [four_products _ _ hand_order three_quarters_order,max_eq_right hand_win.le,
    min_eq_left hand_win.le,quarter_roots.1,quarter_roots.2]
  funext i
  fin_cases i <;> norm_num [handList] <;> ring

theorem hand_scores :
    overlap handList (purePair 2) threeQuarters = √3/2 ∧
    cost handList (purePair 2) threeQuarters ^2 = 2-√3 ∧
    (branch handList threeQuarters 2)^2 + (branch handList threeQuarters 3)^2 = 1/4 := by
  have h := (same_branch _ _ hand_order three_quarters_order hand_win.le).trans quarter_roots.1
  refine ⟨h,?_,?_⟩
  · rw [← overlap_cost,h]; ring
  rw [hand_sorted]
  norm_num [Matrix.cons_val_succ]

theorem row_score :
    handList 0*productEntry handList threeQuarters (0,0) +
      handList 1*productEntry handList threeQuarters (0,1) =
      8*√3/25+6/25 := by
  simp only [productEntry,quarter_roots.1,quarter_roots.2,handList,Matrix.cons_val_one,
    Matrix.cons_val_zero]
  ring

theorem fair_score : overlap handList (purePair 2) (uniform 2) = 28/(25*√2) := by
  rw [same_position _ _ hand_order (by exact le_rfl)
    (mul_le_mul_of_nonneg_right hand_order (sqrt_nonneg _))]
  norm_num [uniform,handList,sqrt_inv]
  ring

def tieSplit : Spectrum 2 :=
  ⟨![16/25,9/25],by intro i; fin_cases i <;> norm_num,by norm_num [Fin.sum_univ_two]⟩

theorem middle_tie :
    productEntry handList tieSplit (0,1) = 12/25 ∧
    productEntry handList tieSplit (1,0) = 12/25 := by
  have ha : √(tieSplit 0) = 4/5 := by
    rw [show tieSplit 0 = (4/5:ℝ)^2 by norm_num [tieSplit],sqrt_sq (by norm_num)]
  have hb : √(tieSplit 1) = 3/5 := by
    rw [show tieSplit 1 = (3/5:ℝ)^2 by norm_num [tieSplit],sqrt_sq (by norm_num)]
  norm_num [productEntry,ha,hb,handList]

theorem tied_positions :
    branch handList tieSplit 1 = branch handList tieSplit 2 ∧
    (label handList tieSplit 1).1 < (label handList tieSplit 2).1 := by
  have he : product handList tieSplit = ![16/25,12/25,12/25,9/25] := by
    have ha : √(tieSplit 0) = 4/5 := by
      rw [show tieSplit 0 = (4/5:ℝ)^2 by norm_num [tieSplit],sqrt_sq (by norm_num)]
    have hb : √(tieSplit 1) = 3/5 := by
      rw [show tieSplit 1 = (3/5:ℝ)^2 by norm_num [tieSplit],sqrt_sq (by norm_num)]
    funext i
    change Fin 4 at i
    fin_cases i <;> norm_num [product,handList,finProdFinEquiv_symm_apply,
      Fin.divNat,Fin.modNat,ha,hb,Matrix.cons_val_succ]
  have hu : Antitone (product handList tieSplit) := by
    rw [he]; exact sorted_four (by norm_num) le_rfl (by norm_num)
  have hz : Equiv.refl _ = Tuple.sortDesc (product handList tieSplit) :=
    Tuple.eq_sortDesc_iff.mpr ⟨hu,fun _ _ h _ => h⟩
  rw [branch,sorted,label,← hz]
  constructor
  · simp only [Function.comp_apply,Equiv.refl_apply,he]; rfl
  exact show (0:Fin 2) < 1 by decide

end Borrowing
