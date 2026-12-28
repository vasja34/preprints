module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace FeedbackLoss


abbrev Table := Fin 4 → Fin 4 → ℝ

def score : Fin 4 → ℝ := ![-3,-1,1,3]

def count : Fin 4 → ℝ := ![6,18,18,6]

def credit (A : Table) (i : Fin 4) := ∑ j, score j * A i j

def drift (A : Table) := ∑ i, ∑ j, |score i - score j| * A i j

def calibrated (A : Table) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = count i) ∧ (∀ j, ∑ i, A i j = count j)

def prefixes (A : Table) : Prop :=
  credit A 0 ≤ 0 ∧ credit A 0 + credit A 1 ≤ 0 ∧
  credit A 0 + credit A 1 + credit A 2 ≤ 0

def extreme : Table := ![![0,3,3,0],![5,0,12,1],![1,12,0,5],![0,3,3,0]]

def diagonal : Table := fun i j => if i = j then count i else 0

def reversed : Table := fun i j => if i = Fin.rev j then count i else 0

def mix (A B : Table) (t : ℝ) : Table := fun i j => (1-t)*A i j + t*B i j

theorem deck_law : calibrated extreme := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [extreme]
  · intro i; fin_cases i <;> norm_num [extreme, count, Fin.sum_univ_four]
  · intro j; fin_cases j <;> norm_num [extreme, count, Fin.sum_univ_four]

theorem deck_prefix : prefixes extreme := by
  norm_num [prefixes, credit, score, extreme, Fin.sum_univ_four]

theorem deck_drift : drift extreme = 112 := by
  norm_num [drift, extreme, score, Fin.sum_univ_four, abs_of_nonneg, abs_of_neg]

theorem base_law : calibrated diagonal ∧ prefixes diagonal ∧ drift diagonal = 0 := by
  unfold calibrated
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [diagonal, count]
  · intro i; simp [diagonal]
  · intro j; simp [diagonal]
  · norm_num [prefixes, credit, score, diagonal, count, Fin.sum_univ_four]
  · norm_num [drift, score, diagonal, count, Fin.sum_univ_four]

theorem reverse_law : calibrated reversed ∧ ¬ prefixes reversed ∧ drift reversed = 144 := by
  have f0 : Fin.rev (0 : Fin 4) = 3 := by decide
  have f1 : Fin.rev (1 : Fin 4) = 2 := by decide
  have f2 : Fin.rev (2 : Fin 4) = 1 := by decide
  have f3 : Fin.rev (3 : Fin 4) = 0 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [reversed, count, f0, f1, f2, f3]
  · intro i; fin_cases i <;> norm_num [reversed, count, Fin.sum_univ_four, f0, f1, f2, f3]
  · intro j; fin_cases j <;> norm_num [reversed, count, Fin.sum_univ_four, f0, f1, f2, f3]
  · norm_num [prefixes, credit, score, reversed, count, Fin.sum_univ_four, f0,f1,f2,f3]
  · norm_num [drift, score, reversed, count, Fin.sum_univ_four, f0,f1,f2,f3]

theorem mix_law {A B : Table} (a : calibrated A) (b : calibrated B)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) : calibrated (mix A B t) := by
  refine ⟨fun i j => add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (a.1 i j))
      (mul_nonneg lo (b.1 i j)), ?_, ?_⟩
  · intro i
    simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, a.2.1, b.2.1]
    ring
  · intro j
    simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, a.2.2, b.2.2]
    ring

theorem mix_credit (A B : Table) (t : ℝ) (i : Fin 4) :
    credit (mix A B t) i = (1-t)*credit A i + t*credit B i := by
  simp only [credit, mix, Fin.sum_univ_four]
  ring

theorem mix_prefix {A B : Table} (a : prefixes A) (b : prefixes B)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) : prefixes (mix A B t) := by
  have f : ∀ x y : ℝ, x ≤ 0 → y ≤ 0 → (1-t)*x+t*y ≤ 0 :=
    fun _ _ u v => add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) u)
                               (mul_nonpos_of_nonneg_of_nonpos lo v)
  simp only [prefixes, mix_credit]
  exact ⟨f _ _ a.1 b.1, by linarith [f _ _ a.2.1 b.2.1], by linarith [f _ _ a.2.2 b.2.2]⟩

theorem mix_drift (A B : Table) (t : ℝ) :
    drift (mix A B t) = (1-t)*drift A + t*drift B := by
  simp only [drift, mix, Fin.sum_univ_four]
  ring

end FeedbackLoss
