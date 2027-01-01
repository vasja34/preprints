import Ternary
namespace Ternary

def probe : Port := ⟨0,0,0,1,0,0,0,0⟩
def sample : Port := ⟨1,1,1,0,0,0,0,0⟩

theorem first_gain : coeff 1 41 1 ^ 2 = 1681 := by decide
theorem delayed_sign : (run 8 probe).da = -38 := by decide
theorem short_failure : (run 3 sample).a = -2 := by decide
theorem short_law (x z y : Int) :
    (run 3 ⟨x,z,z,y,0,0,0,0⟩).a = x - 3*z + y := by
  simp [run, jetStep]
  omega

theorem short_obstruction (x z y : Int)
    (h : y = (run 3 ⟨x,z,z,y,0,0,0,0⟩).a) : x = 3*z := by
  rw [short_law] at h
  omega

def lap (a x d : Int) : Int := d + a*x

theorem plain_lap (x : Int) : lap 0 x 0 = 0 := by simp [lap]
theorem plus_lap (x : Int) : lap 2 x 0 = 2*x := by simp [lap]
theorem opposite_laps (z : Int) :
    (∃ x, lap 2 x 0 = z) ↔ (∃ x, lap (-2) x 0 = z) := by
  constructor <;> rintro ⟨x,h⟩ <;> refine ⟨-x, ?_⟩ <;> simp [lap] at * <;> omega
end Ternary
#print axioms Ternary.first_gain
#print axioms Ternary.delayed_sign
#print axioms Ternary.short_failure
