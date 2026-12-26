module

public import SmithLayers.Stack

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
  [Fintype F] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [DecidableEq E] [DecidableEq F] [DecidableEq C] {J : Matrix E A ℤ}
  {π : Matrix C E ℤ} {K : Matrix E B ℤ} {q : D → ℤ}

def translated (J : Matrix E A ℤ) (K : Matrix E B ℤ) (c : ℤ) :=
  Matrix.fromCols (Matrix.fromRows J 0) (Matrix.fromRows K (c • K))

def extra (π : Matrix C E ℤ) := Matrix.fromBlocks π 0 0 (1 : Matrix E E ℤ)

omit [DecidableEq C] in
theorem raise (a : QuotientRows J π) :
    QuotientRows (Matrix.fromRows J (0 : Matrix E A ℤ)) (extra π) := by
  obtain ⟨L,U,u,v,w⟩ := a
  refine ⟨Matrix.fromCols L 0,Matrix.fromBlocks U 0 0 (1 : Matrix E E ℤ),?_,?_,?_⟩
  · simp [Matrix.fromCols_mul_fromRows,u]
  · simp [extra,Matrix.fromBlocks_mul_fromRows,v]
  · rw [extra,Matrix.fromRows_mul_fromCols,Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,add_zero,zero_add]
    rw [Matrix.fromBlocks_add,w]
    simp [Matrix.fromBlocks_one]

theorem split_bottom (a : Retracts K) (π : Matrix C E ℤ) (c : ℤ) :
    Reform (extra π * Matrix.fromRows K (c • K)) (stack (π * K) c) := by
  obtain ⟨L,e⟩ := a
  refine ⟨1,1, Matrix.fromBlocks 1 0 0 L,Matrix.fromBlocks 1 0 0 K,
    Matrix.one_mul _,Matrix.one_mul _,?_,?_⟩ <;>
    simp only [extra,stack,Matrix.mul_one,Matrix.fromBlocks_mul_fromRows,Matrix.one_mul,
      Matrix.zero_mul,Matrix.mul_smul,add_zero,zero_add,smul_zero,e]

theorem translated_smith (a : QuotientRows J π) (b : Retracts K)
    (s : Smith (π*K) q) (c : ℤ) :
    Smith (translated J K c) (padded A Empty (capped c q)) := by
  have r := stack_smith s c
  exact padded_total (raise a) ⟨((split_bottom b π c).trans r.1.reform).rectangular,r.2⟩

end SmithLayers.Tensor
