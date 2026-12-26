module

public import SmithLayers.Classification

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

open Finset
variable {D B E : Type} [Fintype D] [Fintype B] [Fintype E]
  [DecidableEq D] [DecidableEq B] [DecidableEq E] {M : Matrix E B ℤ} {q : D → ℤ}

/-- On transposition unused rows become zero *source* positions.
Only active factors pass through unchanged. -/
def turned (q : D → ℤ) (s : ℕ) : Active q ⊕ Fin s → ℤ :=
  Sum.elim (fun i => q i.val) (fun _ => 0)

def selectRows (q : D → ℤ) (s : ℕ) : Matrix (Active q ⊕ Fin s) D ℤ :=
  Matrix.of (Sum.elim (fun i j => if i.val = j then 1 else 0) (fun _ _ => 0))

def block (q : D → ℤ) (s : ℕ) := selectRows q s * Matrix.diagonal q

theorem block_action (q : D → ℤ) (s : ℕ) (x : D → ℤ) :
    (block q s).mulVec x =
      (LinearEquiv.sumArrowLequivProdArrow _ _ ℤ ℤ).symm (scaled q x,0) := by
  funext i
  rw [block,← Matrix.mulVec_mulVec]
  rcases i with i|i
  · change _ = q i.val * x i.val
    simp [Matrix.mulVec, dotProduct,selectRows,Matrix.diagonal_apply]
  change _ = (0 : ℤ)
  simp [Matrix.mulVec,dotProduct,selectRows]

theorem select_block (q : D → ℤ) (s : ℕ) :
    selectRows q s * (block q s).transpose = Matrix.diagonal (turned q s) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,block,Matrix.mul_diagonal]
  rcases i with i|i <;> rcases j with j|j <;>
    simp [selectRows,Matrix.diagonal_apply,turned,Subtype.val_inj]
  split <;> simp_all

theorem recover_block (q : D → ℤ) (s : ℕ) :
    (selectRows q s).transpose * Matrix.diagonal (turned q s) = (block q s).transpose := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.transpose_apply, block, Matrix.mul_diagonal]
  cases j <;> simp [selectRows,turned]
  split <;> simp_all

theorem Rectangular.blocks (a : Rectangular M q) :
    ∃ (s : ℕ) (V : Matrix B D ℤ) (W : Matrix D B ℤ)
      (U : Matrix (Active q ⊕ Fin s) E ℤ) (T : Matrix E (Active q ⊕ Fin s) ℤ),
      V * W = 1 ∧ W * V = 1 ∧ U * T = 1 ∧ T * U = 1 ∧ U * (M * V) = block q s := by
  obtain ⟨v,s,u,e⟩ := a
  let t := u.trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℤ ℤ).symm
  refine ⟨s,LinearMap.toMatrix' v.toLinearMap,LinearMap.toMatrix' v.symm.toLinearMap,
    LinearMap.toMatrix' t.toLinearMap,LinearMap.toMatrix' t.symm.toLinearMap,
    (pair_matrices v).1, (pair_matrices v).2,(pair_matrices t).1, (pair_matrices t).2,
    Matrix.mulVec_injective ?_⟩
  funext x
  simp only [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap,
    t,LinearEquiv.trans_apply,e,block_action]



theorem Rectangular.transpose (a : Rectangular M q) :
    ∃ s : ℕ, Rectangular M.transpose (turned q s) := by
  obtain ⟨s,V,W,U,T,v,_,u,t,g⟩ := a.blocks
  have e : V.transpose * (M.transpose * U.transpose) = (block q s).transpose := by
    rw [← g,Matrix.transpose_mul, Matrix.transpose_mul,Matrix.mul_assoc]
  refine ⟨s,Reform.rectangular ⟨U.transpose,T.transpose,selectRows q s * V.transpose,
    W.transpose * (selectRows q s).transpose,?_,?_,?_,?_⟩⟩
  · rw [← Matrix.transpose_mul,t,Matrix.transpose_one]
  · rw [← Matrix.transpose_mul,u,Matrix.transpose_one]
  · rw [Matrix.mul_assoc,e,select_block]
  · rw [Matrix.mul_assoc,recover_block, ← e, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      v, Matrix.transpose_one,Matrix.one_mul]

omit [DecidableEq D] [Fintype D] in
theorem OrderedFactors.turned (a : OrderedFactors q) (s : ℕ) :
    OrderedFactors (Integral.turned q s) := by
  refine ⟨?_,?_⟩
  · rintro (i|i)
    · exact a.1 _
    · exact le_rfl
  rintro (i|i) (j|j)
  · exact a.2 _ _
  · exact Or.inl (dvd_zero _)
  · exact Or.inr (dvd_zero _)
  · exact Or.inl (dvd_zero _)

theorem Smith.transpose (a : Smith M q) : ∃ s : ℕ, Smith M.transpose (turned q s) := by
  obtain ⟨s,r⟩ := a.1.transpose
  exact ⟨s,r,a.2.turned s⟩

open SmithLayers.Weighted in
theorem statistics (n : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (f : ℕ → Z → ℤ) (a : Smith (panel n f).transpose q) :
    ∃ s : ℕ, Smith (cut n f) (padded (Pivots n) (FreeTags n) (turned q s)) := by
  obtain ⟨s,t⟩ := a.transpose
  rw [Matrix.transpose_transpose] at t
  exact ⟨s,augmented_smith n f t⟩


end SmithLayers.Integral
