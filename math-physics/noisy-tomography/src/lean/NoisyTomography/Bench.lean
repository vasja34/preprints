import NoisyTomography.Reconstruction

/-! Three labels, a flat plane, and an inverse calculation by hand. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

namespace Bench
abbrev rowX : Phase OneMode := .inl 0
abbrev rowY : Phase OneMode := .inr 0
abbrev Three := Vec (Fin 3)
def list : Fin 3 → Arrow := ![axis rowX,axis rowY,axis rowX+axis rowY]
def two (a b : ℝ) : Form OneMode :=
  diagonal (Sum.elim (fun _ => a) (fun _ => b))
variable {a b l t : ℝ} {X : Form OneMode}

theorem readings (X : Form OneMode) : values list X =
    ![X rowX rowX, X rowY rowY, X rowX rowX + X rowY rowY + X rowX rowY + X rowY rowX] := by
  funext i
  fin_cases i <;>
    simp [list,values,energy,pair,mulVec,dotProduct,Fintype.sum_sum_type,
      axis,rowX,rowY,OneMode]
  ring

theorem two_read (a b : ℝ) : values list (two a b) = ![a,b,a+b] := by
  rw [readings]
  simp [rowX,rowY,two]

theorem two_pos (ha : 0 < a) (hb : 0 < b) : (two a b).PosDef :=
  Matrix.PosDef.diagonal (by rintro (_|_); exact ha; exact hb)

theorem two_inv (ha : 0 < a) (hb : 0 < b) : (two a b)⁻¹ = two a⁻¹ b⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [two,two,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  cases i <;> simp [ha.ne',hb.ne']

theorem threshold_square (hx : Xᵀ = X) :
    quadratic list 1 X X = 2*(X rowX rowX + X rowY rowY + X rowX rowY)^2 := by
  have h : X rowY rowX = X rowX rowY := congrArg (fun Z : Form OneMode => Z rowX rowY) hx
  unfold rowX rowY at *
  simp [quadratic,B,turn,Matrix.J,readings,dotProduct,trace,Matrix.mul_apply,
    Fintype.sum_sum_type,OneMode,Fin.sum_univ_three,rowX,rowY,h]
  ring

theorem flat_raw : Sharp list 1 := by
  refine ⟨by norm_num, fun X hx => by rw [threshold_square hx]; positivity,
    two (√2)⁻¹ (-(√2)⁻¹),?_,?_,?_⟩
  · exact diagonal_transpose _
  · rw [threshold_square (X := two (√2)⁻¹ (-(√2)⁻¹)) (diagonal_transpose _)]
    simp [two,rowX,rowY]
  · rw [two_read]
    simp [normSq,Fin.sum_univ_three,inv_pow]
    norm_num

theorem gradient (l a b : ℝ) (y : Three) :
    force list l y (two a b) =
    let w := l*(a+b-y 2)
    Matrix.of (fun i j => Sum.elim
      (fun _ => Sum.elim (fun _ => b+l*(a-y 0)+w) (fun _ => w) j)
      (fun _ => Sum.elim (fun _ => w) (fun _ => a+l*(b-y 1)+w) j) i) := by
  rw [force,two_read]
  ext i j
  rcases i with (i|i) <;> rcases j with (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [two,syn,outer,vecMulVec,list,axis,rowX,rowY,turn,Matrix.J,Matrix.mul_apply,
      OneMode,Fintype.sum_sum_type,Fin.sum_univ_three] <;> ring

end Bench
end NoisyTomography
