module

public import SmithLayers.Differences
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section
namespace SmithLayers.Equal

open Finset

def square (m a : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => ((a+i.val).choose j.val : ℤ)

def shift (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℤ :=
  1 + Matrix.of fun i j => Fin.cases (0:ℤ) (fun k => if k.castSucc = i then 1 else 0) j

theorem shift_rows (m a : ℕ) : square (m+1) (a+1) = square (m+1) a * shift m := by
  rw [shift,Matrix.mul_add,Matrix.mul_one]
  ext i j
  induction j using Fin.cases with
  | zero => simp [square,Matrix.mul_apply]
  | succ j =>
    simp [square,Matrix.mul_apply, mul_ite,show a + 1 + i.val = a + i.val + 1 by omega,
      Nat.choose_succ_succ]
    exact add_comm _ _

theorem shift_det (m : ℕ) : (shift m).det = 1 := by
  have e : (shift m).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [shift,ne_of_gt h]
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      have k : j.castSucc ≠ i := ne_of_lt (Fin.castSucc_lt_succ.trans h)
      simp [k]
  rw [Matrix.det_of_isUpperTriangular e]
  apply prod_eq_one
  intro i _
  induction i using Fin.cases with
  | zero => simp [shift]
  | succ i => simp [shift,show i.castSucc ≠ i.succ from ne_of_lt Fin.castSucc_lt_succ]

theorem consecutive_det (m a : ℕ) : (square m a).det = 1 := by
  cases m with
  | zero => simp
  | succ m =>
    induction a with
    | zero =>
      have e : (square (m+1) 0).IsLowerTriangular := by
        intro i j h
        change i.val < j.val at h
        simp [square,Nat.choose_eq_zero_of_lt h]
      rw [Matrix.det_of_isLowerTriangular _ e]
      simp [square]
    | succ a ih => rw [shift_rows,Matrix.det_mul,ih,shift_det,mul_one]

end SmithLayers.Equal
