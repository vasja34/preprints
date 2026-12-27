module

public import SmithEntropy.Marginals

@[expose] public section
noncomputable section

/-! Relative entropy against the product of the marginals. The product assigns at most unit mass to permutations. -/

namespace SmithEntropy.Matching

open Real Equiv
variable {R : Type} [Fintype R] [DecidableEq R]
variable (b : Matrix R R ℤ)

def joint (σ : Perm R) := ∏ j, marginal b j (σ j)
def score (j i : R) := log |(b j i : ℝ)| - log (marginal b j i)

theorem compare_prob {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    p * (log t - log p) ≤ t - p := by
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht hp)) hp.le
  rw [log_div ht.ne' hp.ne', mul_sub p (t/p), mul_div_cancel₀ _ hp.ne',mul_one] at a
  exact a

theorem one_permutation (h : b.det ≠ 0) (σ : Perm R) :
    prob b σ * log (normalizer b) ≤
      (∑ j, prob b σ * score b j (σ j)) + (joint b σ - prob b σ) := by
  rcases (prob_nonneg b σ).eq_or_lt with z|p
  · rw [← z]
    simpa [joint] using (Finset.prod_nonneg (s:=Finset.univ)
      (f:=fun j => marginal b j (σ j)) (fun _ _ => marg_nonneg _ _ _))
  have a (j : R) : 0 < marginal b j (σ j) := p.trans_le (assigned b σ j)
  have b0 := positive b h
  have m0 : mass b σ ≠ 0 := by
    intro e
    rw [prob,e,zero_div] at p
    exact lt_irrefl _ p
  have e : log (prob b σ) = (∑ j, log |(b j (σ j) : ℝ)|) - log (normalizer b) := by
    rw [prob,log_div m0 b0.ne',mass,Real.log_prod (Finset.prod_ne_zero_iff.mp m0)]
  have d := compare_prob p (show 0 < joint b σ from Finset.prod_pos fun j _ => a j)
  rw [e,joint,Real.log_prod (fun j _ => (a j).ne')] at d
  simp only [score, ← Finset.mul_sum,Finset.sum_sub_distrib,joint]
  linarith

theorem one_row (j : R) :
    (∑ σ : Perm R, prob b σ * score b j (σ j)) =
      ∑ i, term (b j i) (marginal b j i) := by
  have expand (i : R) : term (b j i) (marginal b j i) =
      (∑ σ : Perm R, if σ j = i then prob b σ else 0) * score b j i := by
    change _ = marginal b j i * _
    rw [term,score,Real.negMulLog_def];ring
  simp_rw [expand, Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun i (σ : Perm R) =>
    (if σ j = i then prob b σ else 0) * score b j i)]
  apply Finset.sum_congr rfl
  intro σ _
  simp [ite_mul]

theorem entropy_bound (h : b.det ≠ 0) :
    Real.log |(b.det:ℝ)| ≤ ∑ j, ∑ i, term (b j i) (marginal b j i) := by
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun σ _ => one_permutation b h σ)
  rw [← Finset.sum_mul,total b h,one_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    total b h,Finset.sum_comm] at e
  simp_rw [one_row] at e
  apply (Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr h)) (lower b)).trans
  exact e.trans (add_le_of_nonpos_right (sub_nonpos.mpr (product_bound b h)))

end SmithEntropy.Matching
