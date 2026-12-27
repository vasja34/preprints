module
public import BinomialPredicates.Staircase
public import BinomialPredicates.Boundary
public import BinomialPredicates.Search
public import BinomialPredicates.Cost
public import BinomialPredicates.Pascal
public import BinomialPredicates.Capacity
public import BinomialPredicates.Probe
public import BinomialPredicates.Walsh

@[expose] public section
namespace BinomialPredicates

/-! ### Worked reader examples verified inside the kernel (`BinomialPredicates.All`) -/

theorem example_nine_boundary :
    binomSensor 9 6 = false ∧ facSensor 9 6 = true := by
  decide

theorem example_ten_even_collapse :
    binomSensor 10 4 = false ∧ facSensor 10 4 = true := by
  decide

theorem example_fourteen_even_survives :
    binomSensor 14 4 = true ∧ (binomProbe 14 4 - 1) % 14 = 7 := by
  decide

theorem example_thirtyfive_boundary_survives :
    binomSensor 35 10 = true ∧ (binomProbe 35 10 - 1) % 35 = 5 := by
  decide

theorem example_eightyfive_semiprime_collapse :
    binomSensor 85 10 = false ∧ facSensor 85 10 = true := by
  decide

theorem example_factor_thirtyfive :
    (factorSharp binomSensor 35).factors = [5, 7] ∧
    (factorSharp binomSensor 35).trace.length = 8 := by
  decide

theorem example_factor_twelve :
    (factorSharp binomSensor 12).factors = [2, 2, 3] ∧
    (factorSharp binomSensor 12).trace.length = 6 := by
  decide

theorem example_locate_seventyseven :
    (locateSharp binomSensor 77).out = 7 ∧
    (locateSharp binomSensor 77).qs.length = 4 := by
  decide

theorem example_matrix_three_two :
    (List.range 3).map (intervalOverlap 3 2 0) = [2, 1, 0] ∧
    (List.range 3).map (intervalOverlap 3 2 1) = [0, 1, 2] := by
  decide

theorem example_walsh_twenty_sevenths :
    let M : Fin 3 → Fin 3 → ZMod 2 := fun i j =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 1
    let Minv : Fin 3 → Fin 3 → ZMod 2 := fun i j =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 1
      | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 0
    f2Mul Minv M = f2Id 3 ∧
    (let e : Fin 3 → ℤ := fun j => match j with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -1
     let uTrue : Fin 3 → ℕ := fun j => toUnsigned 3 (e j)
     let oracle : ℕ → (Fin 3 → ℕ) → (Fin 3 → ZMod 2) :=
       fun k u => f2MulVec M (fun j => (((uTrue j - u j) / 2 ^ k) % 2 : ℕ))
     (fun j => toSigned 3 (walshDecode Minv oracle 3 j)) = e) := by
  decide

end BinomialPredicates
