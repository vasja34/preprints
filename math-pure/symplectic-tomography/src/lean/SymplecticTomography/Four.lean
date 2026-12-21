import SymplecticTomography.Branches
import SymplecticTomography.Plane

/-! Four inputs with the same six energies. The seventh energy distinguishes
them. One of the mixed columns has a nonempty prescribed tail. -/
noncomputable section
open Matrix Real Set

namespace SymplecticTomography.Four

abbrev I := Fin 2
abbrev x (i : I) : Phase I := .inl i
abbrev y (i : I) : Phase I := .inr i

def S (s u : ℝ) : Sq I := !![s,1;1,u]
def matrix (s u : ℝ) := assemble 1 (S s u)

theorem mem (s u : ℝ) : matrix s u ∈ model I := by
  apply assemble_model PosDef.one
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem entries (s u : ℝ) :
    matrix s u = fromBlocks 1 (S s u) (S s u) !![2+s^2,s+u;s+u,2+u^2] := by
  simp only [matrix,assemble,Matrix.one_mul,Matrix.mul_one,fromBlocks_inj]
  simp only [true_and]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [I,S,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> ring

def seventh : Grid (Phase I) := fun _ => 1

theorem same_six {s u : ℝ} (hs : s^2 = 1) (hu : u^2 = 4) :
    ∀ q ∈ Quadratic.initial I, integerEnergy q (matrix s u) = integerEnergy q (matrix 1 2) := by
  apply (Quadratic.initial_iff (mem _ _) (mem _ _)).mpr
  rw [entries,entries]
  refine ⟨rfl,fun j => ?_,fun i j h => ?_⟩
  · fin_cases j <;> norm_num [Quadratic.Iy,hs,hu]
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem readings {s u : ℝ} (hs : s^2 = 1) (hu : u^2 = 4) :
    let G := matrix s u
    energy (axis (x 0)) G = 1 ∧ energy (axis (x 1)) G = 1 ∧
    energy (axis (x 0) + axis (x 1)) G = 2 ∧ energy (axis (y 0)) G = 3 ∧
    energy (axis (y 1)) G = 6 ∧ energy (axis (x 0) + axis (y 1)) G = 9 ∧
    integerEnergy seventh G = 15 + 4*(s+u) := by
  dsimp only
  simp only [energy_add (symmetric (mem s u).1), energy_axis,pair_axis]
  rw [entries,hs,hu]
  norm_num [x,y,S,I,integerEnergy,seventh,realLabel,energy,pair,Matrix.mulVec,
    dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

theorem seventh_values :
    integerEnergy seventh (matrix 1 2) = 27 ∧ integerEnergy seventh (matrix 1 (-2)) = 11 ∧
    integerEnergy seventh (matrix (-1) 2) = 19 ∧ integerEnergy seventh (matrix (-1) (-2)) = 3 := by
  have h (s u : ℝ) (a : s^2 = 1) (b : u^2 = 4) := (readings a b).2.2.2.2.2.2
  rw [h 1 2 (by norm_num) (by norm_num),h 1 (-2) (by norm_num) (by norm_num),
    h (-1) 2 (by norm_num) (by norm_num),h (-1) (-2) (by norm_num) (by norm_num)]
  norm_num

theorem mixed_data :
    let G := matrix 1 2
    columnCode G 1 0 = 1/√6 ∧ columnCode G 1 1 = 2/√6 ∧ columnCode G 0 0 = 1/√3 ∧
    G (y 0) (y 1) = 3 := by
  norm_num [entries,columnCode,y,S]

end SymplecticTomography.Four
