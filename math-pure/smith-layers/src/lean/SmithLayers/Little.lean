module

public import SmithLayers.Translated

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

def little (c q : ℤ) : Matrix (Fin 4) (Fin 2) ℤ :=
  Matrix.of ![![1,1],![0,c],![0,q],![0,q*c]]

def upperTwo (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1,a],![0,1]]

theorem undo_upper (a : ℤ) : upperTwo a * upperTwo (-a) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,upperTwo]

theorem little_smith (c q : ℤ) : Smith (little c q) ![1, (Int.gcd q c : ℤ)] := by
  constructor
  · apply Reform.rectangular
    refine Reform.of_change (upperTwo (-1)) (upperTwo 1)
      (by simpa using undo_upper (-1)) (undo_upper _) ?_
    intro G _ x
    rw [diagonal]
    simp only [funext_iff,Fin.forall_fin_succ, Fin.forall_fin_zero,and_true,Pi.zero_apply,
      act,Fin.sum_univ_two]
    simp [upperTwo,little]
    have e : c • x 1 = 0 → (q*c) • x 1 = 0 := by
      intro k; rw [mul_smul,k,smul_zero]
    tauto
  constructor
  · intro i
    fin_cases i
    · exact zero_le_one
    exact Int.natCast_nonneg _
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem three_pairs :
    Smith (little 27 9) ![1,9] ∧ Smith (little 27 81) ![1,27] ∧
    Smith (little 27 0) ![1,27] :=
  ⟨little_smith _ _,little_smith _ _,little_smith _ _⟩

end SmithLayers.Tensor
