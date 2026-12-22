module

public import CubicLifts.Select
public import CubicLifts.Exercises

/-! The first collision in increasing abscissa order. -/
@[expose] public section
namespace CubicLifts.FortyOne

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem choice :
    Search.select a = some (6,3,13) ∧ Search.point a 13 3 = U.P ∧ Search.point a 13 6 = V.P := by
  decide +kernel

end CubicLifts.FortyOne
