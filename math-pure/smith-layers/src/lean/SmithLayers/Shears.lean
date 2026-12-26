module

public import SmithLayers.Minors

@[expose] public section

noncomputable section
namespace SmithLayers.Euclid

open SmithLayers.Integral Matrix
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B]
  {M N : Matrix E B ℤ} {i : E} {j : B}

/-- In one pass add specified multiples of row i, retaining that row. -/
def shear (i : E) (g : E → ℤ) : Matrix E E ℤ :=
  1 + Matrix.of (fun a b => if b = i then g a else 0)

omit [DecidableEq B] [Fintype B] in
theorem apply_row (M : Matrix E B ℤ) (i a : E) (g : E → ℤ) (b : B) :
    (shear i g * M) a b = M a b + g a * M i b := by
  rw [shear,Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_apply]
  simp

omit [DecidableEq E] [Fintype E] in
theorem apply_col (M : Matrix E B ℤ) (j b : B) (g : B → ℤ) (a : E) :
    (M * (shear j g).transpose) a b = M a b + g b * M a j := by
  have t := apply_row M.transpose j b g a
  rw [← transpose_transpose (shear j g * M.transpose),transpose_mul,transpose_transpose] at t
  exact t

theorem undo {g : E → ℤ} (h : g i = 0) : shear i (-g) * shear i g = 1 := by
  ext a b
  rw [apply_row]
  simp [shear,Matrix.one_apply,h,eq_comm]
  split_ifs <;> ring

theorem row_equiv (M : Matrix E B ℤ) (i : E) (g : E → ℤ) (h : g i = 0) :
    Reform M (shear i g * M) := by
  exact ⟨1,1,shear i g,shear i (-g),by simp,by simp,by simp,by
    rw [← Matrix.mul_assoc,undo h,Matrix.one_mul,Matrix.mul_one]⟩

theorem col_equiv (M : Matrix E B ℤ) (j : B) (g : B → ℤ) (h : g j = 0) :
    Reform M (M * (shear j g).transpose) := by
  have a := undo h
  have b := undo (show (-g) j = 0 by simp [h])
  rw [neg_neg] at b
  exact ⟨_,(shear j (-g)).transpose,1,1,by rw [← transpose_mul,a,transpose_one],
    by rw [← transpose_mul,b,transpose_one],by simp,by simp⟩

end SmithLayers.Euclid
