module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.MatrixActionAndDirectSum

@[expose] public section

/-! The split behind the last-coordinate operation is computed from the given order. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework

structure Coordinate (i k : Type) [Fintype i] [Fintype k] [DecidableEq i] [DecidableEq k] where
  includeRest : Matrix i k ℤ
  projectLast : Matrix Unit i ℤ
  projectRest : Matrix k i ℤ
  includeLast : Matrix i Unit ℤ
  rest : projectRest * includeRest = 1
  last : projectLast * includeLast = 1
  decomposition : includeRest * projectRest + includeLast * projectLast = 1
  orthogonal : projectLast * includeRest = 0

variable {i k : Type} [Fintype i] [Fintype k] [DecidableEq i] [DecidableEq k]

def coordinate (e : i ≃ (k ⊕ Unit)) : Coordinate i k := by
  open Matrix in
    let u := selImpl ℤ e
    let v := selImpl ℤ e.symm
    have uv : u * v = 1 := by rw [show u * v = _ from sel_identity e e.symm,e.symm_comp_self,one_identity_matrix_action_and_direct_sum]
    have vu : v * u = 1 := by rw [show v * u = _ from sel_identity e.symm e,e.self_comp_symm,one_identity_matrix_action_and_direct_sum]
    let a : Matrix (k ⊕ Unit) k ℤ := fromRows 1 0
    let b : Matrix Unit (k ⊕ Unit) ℤ := fromCols 0 1
    let c : Matrix k (k ⊕ Unit) ℤ := fromCols 1 0
    let d : Matrix (k ⊕ Unit) Unit ℤ := fromRows 0 1
    have ac : a * c + d * b = 1 := by
      simp only [a,c,b,d,fromRows_mul_fromCols,fromBlocks_add,Matrix.mul_one,Matrix.mul_zero,
        add_zero,zero_add,fromBlocks_one]
    refine ⟨u*a,b*v,c*v,u*d,?_,?_,?_,?_⟩
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc v,vu]
      simp [c,a,fromCols_mul_fromRows]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc v,vu]
      simp [b,d,fromCols_mul_fromRows]
    · rw [← Matrix.mul_assoc,← Matrix.mul_assoc (u*d),Matrix.mul_assoc u a,Matrix.mul_assoc u d,
        ← Matrix.add_mul,← Matrix.mul_add,ac,Matrix.mul_one,uv]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc v,vu]
      simp [b,a,fromCols_mul_fromRows]

def lastSplit {n : ℕ} (order : i ≃ Fin (n + 1)) : Coordinate i (Fin n) :=
  coordinate ((order.trans finSumFinEquiv.symm).trans
    (Equiv.sumCongr (Equiv.refl (Fin n)) finOneEquiv))

end HeightTest
