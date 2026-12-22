module

public import Borrowing.Groups

@[expose] public section

/-! The largest list cost controls every column, including zero variance. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
variable (q : ι → ℕ) [∀ j, NeZero (q j)] (w : Catalyst n)

def groupDistance := univ.sup' univ_nonempty (fun j => copiesCost w (q j))

theorem copies_le_group (j : ι) : copiesCost w (q j) ≤ groupDistance q w :=
  le_sup' (fun j => copiesCost w (q j)) (mem_univ j)

theorem group_range : 0 ≤ groupDistance q w ∧ groupDistance q w ≤ 2 := by
  obtain ⟨j,_,h⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty (fun j => copiesCost w (q j))
  unfold groupDistance
  rw [h]
  exact ⟨cost_nonneg _ _ _,cost_le_two _ _ _⟩

theorem correlation_floor {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) :
    1 - groupDistance q w ^ 2 / 2 ≤ correlation q w a := by
  have hv := sum_nonneg (s:=univ) fun j _ => ha j
  have hl : lossSum q w a ≤ (∑ j, a j)*groupDistance q w ^ 2 := by
    rw [lossSum,sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (cost_nonneg _ _ _) (copies_le_group q w j) 2) (ha j)
  unfold correlation
  split
  · exact sub_le_self _ (by positivity)
  next h =>
    have hp := lt_of_le_of_ne hv (Ne.symm h)
    rw [sub_le_sub_iff_left,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hl]

theorem chord_angle {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2) :
    arccos (1-d^2/2) = 2*arcsin (d/2) := by
  have h0 := arcsin_nonneg.mpr (by positivity : 0 ≤ d/2)
  have h1 := arcsin_le_pi_div_two (d/2)
  have ha : cos (2*arcsin (d/2)) = 1-d^2/2 := by
    rw [cos_two_mul',cos_sq',sin_arcsin (by linarith) (by linarith)]
    ring
  rw [← ha,arccos_cos (by linarith) (by linarith)]

theorem correlation_angle {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) :
    arccos (correlation q w a)/(2*π) ≤ arcsin (groupDistance q w/2)/π := by
  have h := arccos_le_arccos (correlation_floor q w ha)
  rw [chord_angle (group_range q w).1 (group_range q w).2] at h
  have hp := pi_pos
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right h hp.le]

end Borrowing
