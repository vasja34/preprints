import Klein.Family.Upper
import Klein.Family.Configurations
/-! The prime-uniform test for exact complexity three. -/
namespace Klein.Family
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def three : Config 3 where
  a := ⟨0,1,0,0⟩
  b := ⟨0,0,1,-1⟩
  c := ⟨0,0,⟨1,-1⟩,⟨-1,-1⟩⟩
  t := ⟨1,⟨0,1⟩,0,0⟩
  u := ⟨1,1,0,⟨1,1⟩⟩
  v := ⟨1,1,⟨1,1⟩,0⟩

def five : Config 5 where
  a := ⟨1,-1,-1,-1⟩
  b := ⟨1,-1,-1,1⟩
  c := ⟨2,⟨-1,1⟩,⟨-1,-1⟩,0⟩
  t := ⟨1,1,⟨0,-1⟩,-1⟩
  u := ⟨1,1,-1,⟨0,-1⟩⟩
  v := ⟨1,1,1,⟨0,1⟩⟩

def minus_seven : Config (-7) where
  a := ⟨0,0,1,-1⟩
  b := ⟨1,-1,-1,1⟩
  c := ⟨2,4,⟨-1,-1⟩,⟨1,-1⟩⟩
  t := ⟨2,2,0,⟨1,-1⟩⟩
  u := ⟨1,1,-1,⟨0,-1⟩⟩
  v := ⟨2,0,⟨1,1⟩,0⟩

theorem three_ok : valid three := by decide +kernel
theorem five_ok : valid five := by decide +kernel
theorem minus_seven_ok : valid minus_seven := by decide +kernel

variable {p : ℕ} [Fact p.Prime] [Large p]

theorem lift_configuration {d : ℤ} (a : Config d) (h : valid a)
    (w : IsSquare (d : F p)) : Nonempty (Circuit (G p) (X p) 4) := by
  obtain ⟨s,k⟩ := w
  exact config_circuit (Zsqrtd.lift ⟨s,k.symm⟩) a h

theorem square_obstruction (w : SquareCase p) :
    Nonempty (Circuit (G p) (X p) 4) := by
  rcases w with w|w|w
  · exact lift_configuration three three_ok (by simpa using w)
  · exact lift_configuration five five_ok (by simpa using w)
  · exact lift_configuration minus_seven minus_seven_ok (by simpa using w)

theorem not_three_if_square (w : SquareCase p) : ¬RCLe (G p) (X p) 3 :=
  failure_iff_circuit.mpr ⟨4,by decide,square_obstruction w⟩

theorem criterion [Mixed p] : ExactThree (G p) (X p) ↔ ¬SquareCase p :=
  ⟨fun h s => not_three_if_square s h.1, exact_three_of_no_roots⟩

end Klein.Family
