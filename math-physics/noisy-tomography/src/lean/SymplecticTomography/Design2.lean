import SymplecticTomography.Checked

/-! One fixed list. All numerical conditions are checked in the kernel. -/
namespace SymplecticTomography.Certificate.Design2
open IntegerTest

def vectors : List (List ℤ) := [
    [1, 0, 0, 0],
    [0, 2, 1, -1],
    [1, 2, 1, -2],
    [2, -1, 1, 0],
    [0, -2, 1, -1],
    [-1, -2, 1, -2],
    [-2, 1, 1, 0]]

def data : Data 2 7 6 where
  labels := vectors
  negative := [
    [1, -1, 0, 0, 0, 0, 0],
    [-9, -1, 1, 0, 0, 0, 0],
    [-9, -1, -1, 2, 0, 0, 0],
    [-288, -11, 16, -32, 27, 0, 0],
    [-612, -11, -43, 108, -153, 99, 0],
    [16, -116, 52, -11, 4, -68, 139]]
  numerator := [
    [-8704, -16, 272, -16, -16, 272, -16],
    [-16, -139, 68, -4, 11, -52, 116],
    [272, 68, -76, 68, -52, 44, -52],
    [-16, -4, 68, -139, 116, -52, 11],
    [-16, 11, -52, 116, -139, 68, -4],
    [272, -52, 44, -52, 68, -76, 68],
    [-16, 116, -52, 11, -4, 68, -139]]
  denominator := 480
  raw := ⟨19379638, 18193513228927, 30376214⟩
  unit := ⟨35005893, 52759754232433, 51728125⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem checked : check data = true := by decide +kernel

theorem result : certified 2 7 vectors (49755852 / 1000000) (86734018 / 1000000) :=
  by convert sound data checked using 1 <;> norm_num [cap, data]

end SymplecticTomography.Certificate.Design2
