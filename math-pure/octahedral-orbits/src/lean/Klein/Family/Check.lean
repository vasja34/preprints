import Klein.Family.Geometry
/-! A finite calculation with three scalar products, not a search through
the points, tuples, or group. The later proof interprets both outcomes. -/
namespace Klein.Family
open Q

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def values (m n : ℤ) : Fin 3 → ℤ :=
  if m = 4 ∧ n = 4 then ![0,2,-2] else ![0,4,-4]

/-- A nonzero integer with all prime divisors at most 7 cannot vanish in
the field of the theorem. The test is used only in this direction. -/
def maybeEq (a b : ℤ) : Bool := !smooth (a-b)

def admissible (a b c d e f : ℤ) : Bool :=
  let z := tri a b c d e f
  let r := a*b*c
  maybeEq z (2*r) || maybeEq z (4*r) || maybeEq z (8*r) || (maybeEq z (6*r) && !(a == b && a == c))

def maybeSix (a b c d e f : ℤ) : Bool := maybeEq (tri a b c d e f) (6*(a*b*c))

def special (a b c d e f : ℤ) : Bool := tri a b c d e f == 6*(a*b*c)

/-- If the face with E,a,b has the exceptional value 6, use it only
when all four faces have that value. Otherwise no extra condition. -/
def eligible (a b : Q ℤ) (n t u v : ℤ) : Bool :=
  let A := a.N
  let B := b.N
  let f := E.dot a
  let g := E.dot b
  let h := a.dot b
  admissible 4 A n f t u && admissible 4 B n g t v && admissible A B n h u v &&
    (!(special 4 A B f g h) ||
       (maybeSix 4 A n f t u && maybeSix 4 B n g t v && maybeSix A B n h u v))

def excluded (d : ℤ) : Bool :=
  d == -448 || d == 512 || d == 80 || d == 768 || d == 2048

def candidate (d : ℤ) : ℤ :=
  if d = 0 then 0 else if d = 64 then 8 else if d = 256 then 16 else if d = 576 then 24 else 32

def cert (a b : Q ℤ) (n t u v : ℤ) : Bool :=
  let d := D a b n t u v
  let s := candidate d
  let f := 2*plane a b
  excluded d || (s*s == d && smooth f && small f (recover a b t u v s) &&
    small f (recover a b t u v (-s)))

def verify (a b : Q ℤ) (n : ℤ) : Bool :=
  allI (fun i => allI (fun j => allI (fun k =>
    let t := values 4 n i
    let u := values a.N n j
    let v := values b.N n k
    !(eligible a b n t u v) || cert a b n t u v)))

def batch (i : I) : Bool :=
  allI (fun j => !(decide (rootPair i j)) ||
    (verify (root i) (root j) 4 && verify (root i) (root j) 8))

theorem table : allI batch = true := by decide +kernel
end Klein.Family
