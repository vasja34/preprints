import Std

namespace Splitting.Tiny

abbrev Mat := Int × Int × Int × Int

def mul (a b : Mat) : Mat :=
  let (r,s,t,u) := a
  let (w,x,y,z) := b
  (r*w+s*y,r*x+s*z,t*w+u*y,t*x+u*z)

def parity (a : Mat) : Mat :=
  let (r,s,t,u) := a
  (r%2,s%2,t%2,u%2)

def swap : Mat := (0,1,1,0)
def one : Mat := (1,0,0,1)

-- Columns of depth sums, plus I, normalized on the right.
def test (comb : Bool) := parity (mul (5,4,(if comb then 5 else 4),13) (2,-1,-1,1))

def Admits (comb : Bool) (x : Mat) :=
  parity (mul x (test comb)) = parity (mul (test comb) x)

theorem flat_matrix : test false = (0,1,1,1) := by rfl

theorem comb_matrix : test true = swap := by rfl

theorem comb_swap : Admits true swap := by rfl

theorem flat_excludes : ¬ Admits false swap := by
  unfold Admits
  rw [flat_matrix]
  decide

theorem flat_unit : Admits false one := by rfl

theorem change (x y z w : Int) :
    Admits true (x,y,z,w) ↔ (x-w)%2 = 0 ∧ (y-z)%2 = 0 := by
  unfold Admits
  rw [comb_matrix]
  simp [mul,parity,swap]
  omega

theorem balanced (x y z w : Int) :
    Admits false (x,y,z,w) ↔ (x+y-w)%2 = 0 ∧ (y-z)%2 = 0 := by
  unfold Admits
  rw [flat_matrix]
  simp [mul,parity]
  omega

theorem allowed_directions (x y z w : Int) :
    (∃ a b c : Int, (x,y,z,w) = (w+4*a,4*b,16*c,w)) ↔
     (x-w)%4 = 0 ∧ y%4 = 0 ∧ z%16 = 0 := by
  constructor
  · rintro ⟨a,b,c,h⟩
    simp at h
    omega
  · intro h
    refine ⟨(x-w)/4,y/4,z/16,?_⟩
    simp
    omega

theorem six_obstruction :
    parity (mul (1,0,0,0) (0,-1,1,3)) ≠ parity (mul (0,-1,1,3) (1,0,0,0)) := by decide

end Splitting.Tiny
