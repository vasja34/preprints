module

public import Borrowing.Equality

@[expose] public section

/-! The boundary obstruction keeps the actual number of positive target entries. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ}

def suppSize (p : Spectrum m) := (univ.filter fun j => p j ≠ 0).card
def rootSum (p : Spectrum m) := ∑ j, √(p j)
def flag (x : ℝ) := if x = 0 then (0:ℝ) else 1

theorem rootSum_pure [NeZero m] : rootSum (purePair m) = 1 := by
  change ∑ j, √(if j = (0 : Fin m) then (1:ℝ) else 0) = 1
  simp [apply_ite sqrt]

theorem rootSum_ge_one (p : Spectrum m) : 1 ≤ rootSum p := by
  rw [← p.unit]
  refine sum_le_sum fun j _ => ?_
  have h := p.nonneg j
  have h1 := p.le_one j
  nlinarith [sq_sqrt h,sqrt_nonneg (p j)]

theorem Catalyst.mass (w : Catalyst n) : 1 ≤ ∑ i, w i := by
  apply w.unit.ge.trans
  exact sum_le_sum fun i _ => by nlinarith [w.nonneg i,w.le_one i]

theorem support_bound (w : Catalyst n) (p : Spectrum m) :
    lengthOf (fun i => flag (branch w p i)) ≤ √((n:ℝ)*suppSize p) := by
  apply sqrt_le_sqrt
  rw [sum_branch w p (fun y => flag y ^ 2)]
  have he : ∑ j, (if p j = 0 then (0:ℝ) else 1) = (suppSize p : ℝ) := by
    simp [suppSize,← sum_boole,ite_not]
  have h : ∀ i, ∑ j, flag (w i * √(p j)) ^ 2 ≤ (suppSize p : ℝ) := by
    intro i
    rw [← he]
    apply sum_le_sum
    intro j _
    by_cases hz : p j = 0
    · simp [hz,flag]
    rw [ite_eq_right hz]
    unfold flag
    split <;> norm_num
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ)
    (fun i _ => h i)

theorem borrowing_obstruction [NeZero m] (w : Catalyst n) (p : Spectrum m) :
    rootSum p - 1 ≤ (∑ i, w i)*(rootSum p - 1) ∧
    (∑ i, w i)*(rootSum p - 1) ≤ √((n:ℝ)*suppSize p)*cost w (purePair m) p := by
  have hr : 0 ≤ rootSum p - 1 := sub_nonneg.mpr (rootSum_ge_one p)
  refine ⟨by simpa using mul_le_mul_of_nonneg_right w.mass hr,?_⟩
  let a := branch w p
  let c := branch w (purePair m)
  have he : (∑ i, w i)*(rootSum p - 1) = ∑ i, (a i-c i) := by
    rw [sum_sub_distrib,branch_mass,branch_mass]
    change _ = _ * rootSum p - _ * rootSum (purePair m)
    rw [rootSum_pure,mul_sub]
  rw [he,cost_symm]
  have hf : ∀ i, a i-c i ≤ flag (a i)*(a i-c i) := by
    intro i
    unfold flag
    split
    · have hc : 0 ≤ c i := branch_nonneg _ _ _
      linarith
    · simp
  refine (sum_le_sum fun i _ => hf i).trans ((le_abs_self _).trans ?_)
  apply (length_cauchy (fun i => flag (a i)) (fun i => a i-c i)).trans
  exact mul_le_mul_of_nonneg_right (support_bound w p) (length_nonneg _)

theorem optimal_obstruction [NeZero m] [NeZero n] (p : Spectrum m) :
    rootSum p - 1 ≤ √((n:ℝ)*suppSize p)*best n (purePair m) p := by
  obtain ⟨w,h⟩ := best_attained (n:=n) (purePair m) p
  rw [← h]
  exact (borrowing_obstruction w p).1.trans (borrowing_obstruction w p).2

end Borrowing
