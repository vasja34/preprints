module

public import LocalPrices.Rank

@[expose] public section
noncomputable section
namespace LocalPrices

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

variable {ι : Type*}

/-- Direct kernel lines have total intersection dimension at most that of C. -/
theorem line_sum (s : Finset ι) (B : ι → L) (C : L)
    (direct : val (⨆ j ∈ s, B j) = ∑ j ∈ s, val (B j)) :
    (∑ i ∈ s, val (C ⊓ B i)) ≤ val C := by
  have h := first_incidence s C B
  rw [direct] at h
  linarith

theorem triple (s : Finset ι) (B : ι → L) (C : L) (m : ι → ℝ)
    (three : s.card = 3) (direct : val (⨆ j ∈ s, B j) = ∑ j ∈ s, val (B j))
    (project : ∀ i ∈ s, val C - val (C ⊓ B i) ≤ m i) :
    2 * val C ≤ ∑ i ∈ s, m i := by
  have k := Finset.sum_le_sum project
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,three] at k
  norm_num at k
  linarith [line_sum s B C direct]

/-- Weighted upper certificate in ambient dimension 2N-3. -/
theorem flat_test (s : Finset ι) (B : ι → L) (C : L) (m : ι → ℝ)
    (three : s.card = 3) (direct : val (⨆ j ∈ s, B j) = ∑ j ∈ s, val (B j))
    (project : ∀ i ∈ s, val C - val (C ⊓ B i) ≤ m i)
    (total u D : ℝ) (relation : total - val C ≤ u) (pos : 0 < D) :
    (2*total-∑ i ∈ s, m i)/D ≤ 2*u/D := by
  apply div_le_div_of_nonneg_right _ pos.le
  linarith [triple s B C m three direct project]

theorem average_step (m l u n d D D' : ℝ) (p : 0 < n*d)
    (pair : D = n*d-D') (relation : m-l ≤ u)
    (bound : n*d*l ≤ D'*m) : D*m ≤ n*d*u := by
  linarith [mul_le_mul_of_nonneg_left relation p.le,congrArg (fun x : ℝ => x*m) pair]

theorem flat_failure (x : ℝ) (tested : 1 ≤ 2*x) : 2/5 < x := by linarith

/-- The relation-space weight transfer, forward implication, with the
weighted and unweighted sums already collected. -/
theorem reverse_forward (D d n s z p u : ℝ) (hd : 0 ≤ d)
    (relations : u ≤ (n-1)*s-z) (original : D*(s-p) ≤ d*u) :
    d*z-D*p ≤ ((n-1)*d-D)*s := by
  linarith [mul_le_mul_of_nonneg_left relations hd]

theorem reverse_back (D d s u total xm pm : ℝ) (hd : 0 ≤ d)
    (bound : total-s ≤ u) (weights : xm = d*total-D*pm)
    (relation : d*s ≤ xm) : D*pm ≤ d*u := by
  linarith [mul_le_mul_of_nonneg_left bound hd]

theorem reflected_test (d e s z m : ℝ)
    (total : (d+e)*s-z ≤ m) (reflected : z ≤ e*s) :
    d*s ≤ m := by linarith

theorem fourth_weight (p a : ℝ) (line : 2-5*p ≤ 1)
    (plane : 6 - 5*a ≤ 2) (sum : p+a=1) : p=1/5 := by linarith

theorem wrong_average : (3:ℝ)*(2/5) < (1+1+1+2)/4 := by norm_num
end LocalPrices
