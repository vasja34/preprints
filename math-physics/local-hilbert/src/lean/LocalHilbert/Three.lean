module

public import LocalHilbert.Certificate
public import Mathlib.Tactic.FinCases

/-! Vectors and linear forms in dimension three. Coordinates are low bit first. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Three
open Finset


def u (j : Fin 8) : Vec 3 := fun i => if j.val.testBit i.val then 1 else 0

def row (i : Fin 3) : Form 3 := LinearMap.proj i

def phi (j : Fin 8) := u j 0 • row 0 + u j 1 • row 1 + u j 2 • row 2

def cols (x y z : Vec 3) : Mat 3 := dyad x (row 0) + dyad y (row 1) + dyad z (row 2)

def mat (i j k : Fin 8) := cols (u i) (u j) (u k)

theorem expand (x : Vec 3) : x = x 0 • u 1 + x 1 • u 2 + x 2 • u 4 := by
  ext i
  fin_cases i <;> simp [u,Nat.testBit]

theorem vec_all (x : Vec 3) : ∃ i, x = u i := by
  have h : ∀ a b c : Bit, ∃ i, a • u 1 + b • u 2 + c • u 4 = u i := by
    decide +kernel
  rw [expand x]
  exact h _ _ _

theorem form_all (v : Form 3) : ∃ i, v = phi i := by
  let t : Vec 3 := ![v (u 1),v (u 2),v (u 4)]
  obtain ⟨i,h⟩ := vec_all t
  refine ⟨i,LinearMap.ext fun x => ?_⟩
  conv_lhs => rw [expand x]
  rw [map_add,map_add,map_smul,map_smul,map_smul,phi,← h]
  change x 0 * v (u 1) + x 1 * v (u 2) + x 2 * v (u 4) =
    v (u 1) * x 0 + v (u 2) * x 1 + v (u 4) * x 2
  ring

theorem mat_all (B : Mat 3) : ∃ i j k, B = mat i j k := by
  obtain ⟨i,hi⟩ := vec_all (B (u 1))
  obtain ⟨j,hj⟩ := vec_all (B (u 2))
  obtain ⟨k,hk⟩ := vec_all (B (u 4))
  refine ⟨i,j,k,LinearMap.ext fun x => ?_⟩
  conv_lhs => rw [expand x]
  rw [map_add,map_add,map_smul,map_smul,map_smul,hi,hj,hk]
  rfl

def X := mat 2 4 3
def Y := mat 4 3 6

theorem trace_cols (B : Mat 3) (i j k) :
    tr (B * mat i j k) = B (u i) 0 + B (u j) 1 + B (u k) 2 := by
  simp only [mat,cols,mul_add,show ∀ V W : Mat 3, tr (V+W) = tr V + tr W from
    fun _ _ => map_add _ _ _,test]
  rfl

def crossings (B : Mat 3) := pulse (B (u 2) 0 + B (u 4) 1 + B (u 3) 2) +
    pulse (B (u 4) 0 + B (u 3) 1 + B (u 6) 2) +
    pulse ((B (u 2) 0 + B (u 4) 1 + B (u 3) 2) + (B (u 4) 0 + B (u 3) 1 + B (u 6) 2))

theorem crossings_real (B : Mat 3) :
    (crossings B : ℝ) = hit (tr (B*X)) + hit (tr (B*Y)) + hit (tr (B*(X+Y))) := by
  have hh (V W : Mat 3) : tr (V+W) = tr V + tr W := map_add _ _ _
  simp only [X,Y,mul_add,hh,trace_cols,crossings,Nat.cast_add,pulse_cast]

end LocalHilbert.Three
