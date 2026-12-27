module

public import Mathlib

/-! Finite complex matrices. Trace-duality and spectral tests are proved here. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Quantum
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Op (ι : Type) := Matrix ι ι ℂ

variable {X Y : Op ι}

def rt (X : Op ι) : ℝ := X.trace.re

theorem positive_product (hx : PosSemidef X) (hy : PosSemidef Y) : 0 ≤ rt (X * Y) := by
  let Z := CFC.sqrt X
  have hz : PosSemidef Z := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hp := (hy.mul_mul_conjTranspose_same Z).trace_nonneg
  have he : Z * Z = X := CFC.sqrt_mul_sqrt_self X (nonneg_iff_posSemidef.mpr hx)
  rw [hz.isHermitian.eq,trace_mul_cycle,he] at hp
  exact (Complex.nonneg_iff.mp hp).1

def rotate (U : unitary (Op ι)) (x : ι → ℝ) : Op ι :=
  Unitary.conjStarAlgAut ℂ (Op ι) U (diagonal fun i => (x i : ℂ))

theorem rotate_pos (U : unitary (Op ι)) {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) :
    PosSemidef (rotate U x) := by
  have hh : PosSemidef (diagonal fun i => (x i : ℂ)) :=
    posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨h i,rfl⟩
  exact hh.mul_mul_conjTranspose_same U.val

theorem rotate_mul (U : unitary (Op ι)) (x y : ι → ℝ) :
    rotate U x * rotate U y = rotate U (fun i => x i * y i) := by
  simp only [rotate,← map_mul,diagonal_mul_diagonal,Complex.ofReal_mul]

theorem rotate_sub (U : unitary (Op ι)) (x y : ι → ℝ) :
    rotate U x - rotate U y = rotate U (fun i => x i - y i) := by
  simp only [rotate,← map_sub,diagonal_sub,Complex.ofReal_sub]

theorem rotate_add (U : unitary (Op ι)) (x y : ι → ℝ) :
    rotate U x + rotate U y = rotate U (fun i => x i + y i) := by
  simp only [rotate,← map_add,diagonal_add,Complex.ofReal_add]

theorem rotate_one (U : unitary (Op ι)) : rotate U (fun _ => 1) = 1 := by
  simp only [rotate,Complex.ofReal_one,diagonal_one,map_one]

theorem rotate_trace (U : unitary (Op ι)) (x : ι → ℝ) :
    rt (rotate U x) = ∑ i, x i := by
  rw [rt,rotate,Unitary.conjStarAlgAut_apply,trace_mul_cycle,U.property.1,one_mul,
    trace_diagonal,Complex.re_sum]
  simp

end LocalHilbert.Quantum
