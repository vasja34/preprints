module

public import Borrowing.Hierarchy
public import Borrowing.MomentIdentity
public import Borrowing.EnergyBounds
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! A rational pair with the same entropy and unequal second moments. -/
noncomputable section
namespace Borrowing
open Real Finset

def threeLeft : Spectrum 3 :=
  ⟨![1/2,4/9,1/18],by intro j; fin_cases j <;> norm_num,by norm_num [Fin.sum_univ_succ]⟩

def threeRight : Spectrum 3 :=
  ⟨![2/3,1/6,1/6],by intro j; fin_cases j <;> norm_num,by norm_num [Fin.sum_univ_succ]⟩

theorem left_moments (k : ℕ) : moment threeLeft k =
    1/2 * (log 2)^k + 4/9 * (2*log 3-2*log 2)^k + 1/18 * (log 2+2*log 3)^k := by
  have ha : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
  have hb : log (9:ℝ) = 2*log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num,log_pow]; norm_num
  have hc : log (18:ℝ) = log 2 + 2*log 3 := by
    rw [show (18:ℝ)=2*9 by norm_num,log_mul (by norm_num) (by norm_num),hb]
  have hf : -log ((4:ℝ)/9) = 2*log 3-2*log 2 := by
    rw [log_div (by norm_num) (by norm_num),ha,hb]; ring
  simp [moment,threeLeft,Fin.sum_univ_succ,hf,hc,add_assoc]

theorem right_moments (k : ℕ) : moment threeRight k =
    2/3 * (log 3-log 2)^k + 1/3 * (log 2+log 3)^k := by
  have ha : log (6:ℝ) = log 2 + log 3 := by
    rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  have hf : -log ((2:ℝ)/3) = log 3-log 2 := by
    rw [log_div (by norm_num) (by norm_num)]; ring
  simp [moment,threeRight,Fin.sum_univ_succ,hf,ha]
  ring

theorem exact_entropy :
    entropy threeLeft = log 3 - log 2/3 ∧ entropy threeRight = log 3 - log 2/3 := by
  rw [← moment_one,← moment_one,left_moments,right_moments]
  constructor <;> ring

theorem exact_second :
    moment threeRight 2 - moment threeLeft 2 = log (4/3) * log (27/4) / 3 := by
  have ha : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  have hb : log (27:ℝ) = 3*log 3 := by
    rw [show (27:ℝ)=3^3 by norm_num,log_pow]; norm_num
  rw [left_moments,right_moments,log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num),ha,hb]
  ring

theorem exact_order_two :
    agrees 2 threeLeft threeRight ∧ moment threeLeft 2 < moment threeRight 2 := by
  refine ⟨(agrees_two _ _).mpr (exact_entropy.1.trans exact_entropy.2.symm),?_⟩
  rw [← sub_pos,exact_second]
  exact div_pos (mul_pos (log_pos (by norm_num)) (log_pos (by norm_num))) (by norm_num)

theorem exact_pair (n : ℕ) [NeZero n] (hl : 8 ≤ log n) :
    log (4/3)*log (27/4)/3 / converseBudget 3 2 ≤ (log n)^2 * best n threeLeft threeRight ∧
    (log n)^2 * best n threeLeft threeRight ≤ (log n)^2 * cost (profile 2 n) threeLeft threeRight ∧
    (log n)^2 * cost (profile 2 n) threeLeft threeRight ≤ momentBudget 3 2 := by
  have h := hierarchy 3 2 n (by norm_num [width]; exact hl) _ _ exact_order_two.1
  rw [abs_of_pos (sub_pos.mpr exact_order_two.2),exact_second] at h
  exact h

end Borrowing
