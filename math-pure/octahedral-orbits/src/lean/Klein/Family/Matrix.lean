import Klein.Family.Ring
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! A split quaternion basis for every prime greater than seven. -/
namespace Klein.Family
open Matrix
open scoped MatrixGroups
abbrev G (p : ℕ) := PGL(2,F p)
abbrev M (p : ℕ) := Matrix (Fin 2) (Fin 2) (F p)
abbrev L (p : ℕ) := GL (Fin 2) (F p)

variable {p : ℕ} [Fact p.Prime]
noncomputable section

def A (p : ℕ) [Fact p.Prime] : F p := Classical.choose (ZMod.sq_add_sq p (-1))
def B (p : ℕ) [Fact p.Prime] : F p :=
  Classical.choose (Classical.choose_spec (ZMod.sq_add_sq p (-1)))

theorem basis_sq (p : ℕ) [Fact p.Prime] : A p ^ 2 + B p ^ 2 = -1 :=
  Classical.choose_spec (Classical.choose_spec (ZMod.sq_add_sq p (-1)))

namespace Q

def mat (v : V p) : M p :=
  !![v.r+A p*v.i-B p*v.k, v.j+B p*v.i+A p*v.k;
     -v.j+B p*v.i+A p*v.k, v.r-A p*v.i+B p*v.k]

def vec (m : M p) : V p :=
  let x := m 0 0-m 1 1
  let y := m 0 1+m 1 0
  ⟨(m 0 0+m 1 1)/2,(-A p*x-B p*y)/2,(m 0 1-m 1 0)/2,(B p*x-A p*y)/2⟩

theorem mat_vec [Large p] (m : M p) : (vec m).mat = m := by
  have := two (p:=p)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,vec] <;> field_simp
  · linear_combination (m 1 1-m 0 0)*basis_sq p
  · linear_combination (-m 0 1-m 1 0)*basis_sq p
  · linear_combination (-m 0 1-m 1 0)*basis_sq p
  · linear_combination (m 0 0-m 1 1)*basis_sq p

theorem vec_mat [Large p] (v : V p) : vec v.mat = v := by
  have := two (p:=p)
  ext <;> simp [mat,vec] <;> field_simp
  · ring
  · linear_combination (-2*v.i)*basis_sq p
  · ring
  · linear_combination (-2*v.k)*basis_sq p

theorem mat_inj [Large p] : Function.Injective (mat (p:=p)) :=
  Function.LeftInverse.injective vec_mat

theorem mat_prod (a b : V p) : (a.prod b).mat = a.mat * b.mat := by
  simp only [mat,prod,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-a.i*b.i-a.k*b.k) * basis_sq p
  · linear_combination (a.k*b.i-a.i*b.k) * basis_sq p
  · linear_combination (-a.k*b.i+a.i*b.k) * basis_sq p
  · linear_combination (-a.i*b.i-a.k*b.k) * basis_sq p

theorem mat_sc (s : F p) (a : V p) : (sc s a).mat = s • a.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,sc] <;> ring

theorem mat_e : (e : V p).mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,e]

theorem det (a : V p) : a.mat.det = a.N := by
  simp [mat,Matrix.det_fin_two,N,dot]
  linear_combination (-a.i^2-a.k^2) * basis_sq p

end Q
end
end Klein.Family
