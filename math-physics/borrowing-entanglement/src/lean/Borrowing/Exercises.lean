module

public import Borrowing.HandCheck
public import Borrowing.TreeForm

@[expose] public section

/-! Flat lists, a reversed input and an invalid fraction. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n q : ℕ}

def flat (n : ℕ) [NeZero n] : Catalyst n :=
  ⟨fun _ => 1/√n,fun _ => by positivity,by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,one_pow,
      sq_sqrt (Nat.cast_nonneg _)]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp⟩

theorem flat_overlap (n q : ℕ) [NeZero n] [NeZero q] :
    overlap (flat n) (purePair q) (uniform q) = 1/√q := by
  rw [← raw_of_ordered _ (fun _ _ _ => le_rfl),rawCopy]
  have he (i) (hi : i ∈ range n) : extended (flat n) i * extended (flat n) (i/q) =
      extended (flat n) i ^ 2 := by
    have h := mem_range.mp hi
    rw [extended,extended,dite_eq_left h,dite_eq_left ((Nat.div_le_self i q).trans_lt h),sq]
    rfl
  rw [sum_congr rfl he,unit_range]

theorem flat_double (n : ℕ) [NeZero n] :
    copyError (flat n) 2 = √(2-√2) ∧ overlap (flat n) (purePair 2) (uniform 2)^2 = 1/2 := by
  have hs : (√(2:ℝ))^2 = 2 := sq_sqrt (by norm_num)
  have hf := flat_overlap n 2
  rw [Nat.cast_ofNat] at hf
  have hc := overlap_cost (flat n) (purePair 2) (uniform 2)
  rw [hf] at hc
  constructor
  · unfold copyError
    rw [← sqrt_sq (cost_nonneg _ _ _),← hc]
    congr 1
    field_simp
    linarith only [hs]
  rw [hf,div_pow,one_pow,hs]

def reversedHand : Catalyst 2 :=
  ⟨![3/5,4/5],by intro i; fin_cases i <;> norm_num,by norm_num [Fin.sum_univ_two]⟩

def nineTenths : Spectrum 2 :=
  ⟨![9/10,1/10],by intro i; fin_cases i <;> norm_num,by norm_num [Fin.sum_univ_two]⟩

theorem reversed_sorted : rearrange reversedHand = handList := by
  apply Subtype.ext
  apply ordered_ext (rearrange_ordered _)
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [handList]
  intro f
  exact (sum_sorted reversedHand f).trans (by
    simp only [handList,reversedHand,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring)

theorem reversed_score : overlap reversedHand (purePair 2) nineTenths = 3/√10 ∧
    cost reversedHand (purePair 2) nineTenths = √(2-6/√10) := by
  have ha : √(nineTenths 0) = 3/√10 := by
    rw [show nineTenths 0 = 3^2/10 by norm_num [nineTenths],
      sqrt_div (by norm_num),sqrt_sq (by norm_num)]
  have hb : √(nineTenths 1) = 1/√10 := by
    rw [show nineTenths 1 = 1/10 by norm_num [nineTenths],
      sqrt_div (by norm_num),sqrt_one]
  have hf : overlap reversedHand (purePair 2) nineTenths = 3/√10 := by
    have h : handList 0*√(nineTenths 1) ≤ handList 1*√(nineTenths 0) := by
      rw [ha,hb]
      change 4/5*(1/√10) ≤ 3/5*(3/√10)
      field_simp
      norm_num
    have he := same_branch handList nineTenths hand_order (by norm_num [nineTenths]) h
    rw [← reversed_sorted,overlap,rearrange_branch,rearrange_branch] at he
    exact he.trans ha
  refine ⟨hf,?_⟩
  rw [← sqrt_sq (cost_nonneg _ _ _),← overlap_cost,hf]
  congr 1
  ring

theorem negative_rejected (p : Spectrum n) (i : Fin n) {x : ℝ} (hx : x < 0) : p i ≠ x :=
  ne_of_gt (hx.trans_le (p.nonneg _))

end Borrowing
