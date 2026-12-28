module

public import OneTail.Rank

@[expose] public section
noncomputable section
namespace OneTail

variable {ι κ : Type*}

/-- Assign an atom to one of the M bins. 'load' is its current row,
'center' the mean before assignment and 'mean' the increment of that mean. -/
theorem greedy_step (s : Finset κ) (load : κ → ℝ) (center w mean : ℝ) (j : κ)
    (hj : j ∈ s) (centered : ∑ b ∈ s, (load b - center) = 0)
    (fixed : (s.card : ℝ)*mean = w) [DecidableEq κ] :
    (∑ b ∈ s, (load b - center - mean + if b = j then w else 0)^2) -
      (∑ b ∈ s, (load b - center)^2) =
      2*w*(load j-center) + w^2 - w*mean := by
  have plus : ∀ b, (load b - center - mean + if b = j then w else 0)^2 =
      (load b-center)^2 - 2*mean*(load b-center) + mean^2 +
       if b = j then 2*w*(load j-center-mean)+w^2 else 0 := by
    intro b
    split
    · subst b
      ring
    · ring
  simp only [plus, Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.mul_sum,
    centered, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left hj]
  linarith [congrArg (fun x : ℝ => x*mean) fixed]

/-- Choosing a smallest weighted load bounds the linear variation by zero. -/
theorem min_score (s : Finset κ) (score : κ → ℝ) (j : κ) (hj : j ∈ s)
    (low : ∀ b ∈ s, score j ≤ score b) (center : ℝ)
    (avg : ∑ b ∈ s, score b = s.card*center) : score j ≤ center := by
  have h : ∑ _ ∈ s, score j ≤ ∑ b ∈ s, score b :=
    Finset.sum_le_sum (fun i hi => low i hi)
  rw [Finset.sum_const,nsmul_eq_mul,avg] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast Finset.card_pos.mpr ⟨j,hj⟩)

/-- Total quadratic increment after the greedy assignment for all preceding words. -/
theorem release (s : Finset ι) (p w diff : ι → ℝ) (limit : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ limit)
    (choice : ∑ i ∈ s, p i * diff i ≤ 0) :
    ∑ i ∈ s, p i * (diff i + w i ^ 2) ≤ limit * ∑ i ∈ s, p i*w i := by
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  refine (add_le_of_nonpos_left choice).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [←mul_assoc, mul_comm limit, mul_assoc, pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hw i hi).2 (hw i hi).1) (hp i hi)

theorem repair (left right target : ℕ) (mass : left+right = 2*target)
    (extra : target ≤ left) : right + (left-target) = target := by omega

end OneTail
