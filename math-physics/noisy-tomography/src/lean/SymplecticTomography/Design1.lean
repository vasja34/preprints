import SymplecticTomography.Checked

/-! One fixed list. All numerical conditions are checked in the kernel. -/
namespace SymplecticTomography.Certificate.Design1
open IntegerTest

def vectors : List (List ℤ) := [
    [1, 0],
    [0, 1],
    [1, 1]]

def data : Data 1 3 2 where
  labels := vectors
  negative := [
    [1, -1, 0],
    [-1, -1, 1]]
  numerator := [
    [-1, 1, 1],
    [1, -1, 1],
    [1, 1, -1]]
  denominator := 2
  raw := ⟨1870829, 1500000000000, 0⟩
  unit := ⟨2236068, 3000000000000, 0⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem checked : check data = true := by decide +kernel

theorem result : certified 1 3 vectors (1870829 / 1000000) (2236068 / 1000000) :=
  by convert sound data checked using 1 <;> norm_num [cap, data]

end SymplecticTomography.Certificate.Design1
