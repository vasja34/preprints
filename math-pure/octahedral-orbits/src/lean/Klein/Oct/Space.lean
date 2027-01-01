import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Klein.Circuit

/-!
The split quaternion coordinates used below are four coordinates on ordinary
2 by 2 matrices. The group in the theorem is mathlib's PGL, with its usual
center quotient. Nothing about subgroups of PGL is assumed.
-/
namespace Klein.Oct
open Matrix
open scoped MatrixGroups
abbrev F := ZMod 173
instance : Fact (Nat.Prime 173) := ⟨by decide +kernel⟩
abbrev G := PGL(2,F)
abbrev M := Matrix (Fin 2) (Fin 2) F
abbrev L := GL (Fin 2) F

@[ext] structure V where
  r : F
  i : F
  j : F
  k : F
  deriving DecidableEq, Repr

namespace V
def dot (a b : V) : F := a.r*b.r+a.i*b.i+a.j*b.j+a.k*b.k
def N (a : V) : F := dot a a
def sc (s : F) (a : V) : V := ⟨s*a.r,s*a.i,s*a.j,s*a.k⟩
def add (a b : V) : V := ⟨a.r+b.r,a.i+b.i,a.j+b.j,a.k+b.k⟩
def cj (a : V) : V := ⟨a.r,-a.i,-a.j,-a.k⟩
def prod (a b : V) : V :=
  ⟨a.r*b.r-a.i*b.i-a.j*b.j-a.k*b.k,
   a.r*b.i+a.i*b.r+a.j*b.k-a.k*b.j,
   a.r*b.j-a.i*b.k+a.j*b.r+a.k*b.i,
   a.r*b.k+a.i*b.j-a.j*b.i+a.k*b.r⟩

def e : V := ⟨1,0,0,0⟩
def E : V := ⟨2,0,0,0⟩

theorem dot_comm (a b : V) : a.dot b = b.dot a := by unfold dot; ring
theorem dot_sc (s t : F) (a b : V) : (sc s a).dot (sc t b) = s*t*a.dot b := by
  simp only [dot,sc]; ring
theorem N_sc (s : F) (a : V) : (sc s a).N = s^2 * a.N := by
  rw [N,dot_sc,sq,N]
theorem dot_prod_l (x a b : V) :
    (x.prod a).dot (x.prod b) = x.N * a.dot b := by
  simp only [prod,N,dot]; ring
theorem dot_prod_r (x a b : V) :
    (a.prod x).dot (b.prod x) = x.N * a.dot b := by
  simp only [prod,N,dot]; ring
theorem N_prod (a b : V) : (a.prod b).N = a.N*b.N := dot_prod_l a b b
theorem sc_mul (s t : F) (a : V) : sc s (sc t a) = sc (s*t) a := by
  ext <;> simp [sc,mul_assoc]
@[simp] theorem sc_one (a : V) : sc 1 a = a := by ext <;> simp [sc]
@[simp] theorem prod_e (a : V) : a.prod e = a := by ext <;> simp [prod,e]
@[simp] theorem e_prod (a : V) : e.prod a = a := by ext <;> simp [prod,e]

/-- 80 is a square root of -1 modulo 173. -/
def mat (a : V) : M := !![a.r+80*a.i,a.j+80*a.k; -a.j+80*a.k,a.r-80*a.i]
def vec (b : M) : V :=
  ⟨(b 0 0+b 1 1)/2,(b 0 0-b 1 1)/(2*80),(b 0 1-b 1 0)/2,(b 0 1+b 1 0)/(2*80)⟩

theorem two : (2 : F) ≠ 0 := by decide
theorem eighty : (80 : F) ≠ 0 := by decide
theorem omega_sq : (80 : F)^2 = -1 := by decide

theorem mat_vec (m : M) : (vec m).mat = m := by
  have := two
  have := eighty
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,vec] <;> field_simp <;> ring

theorem vec_mat (v : V) : vec v.mat = v := by
  have := two
  have := eighty
  ext <;> simp [mat,vec] <;> field_simp <;> ring

theorem mat_inj : Function.Injective mat := Function.LeftInverse.injective vec_mat

theorem mat_prod (a b : V) : (a.prod b).mat = a.mat * b.mat := by
  simp only [mat,prod,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | linear_combination (-a.i*b.i-a.k*b.k) * omega_sq
          | linear_combination (a.k*b.i-a.i*b.k) * omega_sq
          | linear_combination (-a.k*b.i+a.i*b.k) * omega_sq

theorem mat_sc (s : F) (a : V) : (sc s a).mat = s • a.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,sc] <;> ring

theorem mat_e : e.mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,e]

theorem det (a : V) : a.mat.det = a.N := by
  simp [mat,Matrix.det_fin_two,N,dot]
  linear_combination (-a.i^2-a.k^2) * omega_sq

theorem cj_prod (a : V) : a.cj.prod a = sc a.N e := by
  ext <;> simp [cj,prod,N,dot,sc,e] <;> ring

end V
end Klein.Oct
