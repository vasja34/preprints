import Std

namespace Splitting.Coefficients

abbrev Table := Int × Int × Int × Int

def mul (a b : Table) : Table :=
  let (r,s,t,u) := a
  let (w,x,y,z) := b
  (r*w+s*y,r*x+s*z,t*w+u*y,t*x+u*z)

def det (v : Table) : Int :=
  let (a,b,c,d) := v
  a*d-b*c

def adj (v : Table) : Table :=
  let (a,b,c,d) := v
  (d,-b,-c,a)

def plus (v w : Table) : Table :=
  let (a,b,c,d) := v
  let (e,f,g,h) := w
  (a+e,b+f,c+g,d+h)

def scalar (x : Int) : Table := (x,0,0,x)

theorem reverse (v : Table) : adj (adj v) = v := by simp [adj]

theorem sides (v : Table) :
    mul v (adj v) = scalar (det v) ∧ mul (adj v) v = scalar (det v) := by
  simp [mul,adj,scalar,det]
  grind

theorem cross_terms (v w : Table) :
    plus (mul v (adj w)) (mul w (adj v)) =
      scalar (det (plus v w) - det v - det w) := by
  simp [mul,adj,plus,scalar,det]
  grind

def coordinates (x : Table) : Int × Int × Int :=
  let (a,b,c,d) := x
  (a-d,b,c)

theorem direction (r y z h : Int) :
    coordinates (mul (adj (r,y,z,0)) (h,0,0,1)) = (-r,-y,-h*z) := by
  simp [mul,coordinates,adj]
  grind

theorem principal (v w x : Table) :
    plus (mul v (adj x)) (plus (mul w (adj w)) (mul x (adj v))) =
    plus (mul (adj v) x) (plus (mul (adj w) w) (mul (adj x) v)) := by
  simp [mul,adj,plus]
  grind

theorem commutation (a x y : Table) (h : mul x a = mul a y)
    (d : Int) : mul (plus x (scalar d)) a = mul a (plus y (scalar d)) := by
  simp [mul,plus,scalar] at *
  grind

theorem projection (x y z w : Int) :
    mul (x,y,z,w) (0,-1,1,3) =
      (y,-x+3*y,w,-z+3*w) := by
  simp [mul]
  grind

theorem factorial_loss : (2:Int)*0%2 = 2*1%2 ∧ (6:Int)*0%3 = 6*1%3 ∧ (0:Int) ≠ 1 := by decide

end Splitting.Coefficients
