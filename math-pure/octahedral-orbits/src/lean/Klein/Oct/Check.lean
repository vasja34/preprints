import Klein.Oct.Reconstruction
/-! A finite calculation with three scalar products, not a search through
the points, tuples, or group. The later proof interprets both outcomes. -/
namespace Klein.Oct
open V

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def values (m n : F) : Fin 3 → F :=
  if m = 4 ∧ n = 4 then ![0,2,-2] else ![0,4,-4]

def admissible (a b c d e f : F) : Bool :=
  let z := tri a b c d e f
  let r := a*b*c
  z == 2*r || z == 4*r || z == 8*r || (z == 6*r && !(a == b && a == c))

def special (a b c d e f : F) : Bool := tri a b c d e f == 6*(a*b*c)

/-- If the face with E,a,b has the exceptional value 6, use it only
when all four faces have that value. Otherwise no extra condition. -/
def eligible (a b : V) (n t u v : F) : Bool :=
  let A := a.N
  let B := b.N
  let f := E.dot a
  let g := E.dot b
  let h := a.dot b
  admissible 4 A n f t u && admissible 4 B n g t v && admissible A B n h u v &&
    (!(special 4 A B f g h) ||
       (special 4 A n f t u && special 4 B n g t v && special A B n h u v))

def excluded (d : F) : Bool :=
  d == -448 || d == 512 || d == 80 || d == 768 || d == 2048

def candidate (d : F) : F :=
  if d = 0 then 0 else if d = 64 then 8 else if d = 256 then 16 else if d = 576 then 24 else 32

def cert (a b : V) (n t u v : F) : Bool :=
  let d := D a b n t u v
  let s := candidate d
  let f := 2*plane a b
  excluded d || (s*s == d && !(f == 0) && small f (recover a b t u v s) &&
    small f (recover a b t u v (-s)))

def verify (a b : V) (n : F) : Bool :=
  allI (fun i => allI (fun j => allI (fun k =>
    let t := values 4 n i
    let u := values a.N n j
    let v := values b.N n k
    !(eligible a b n t u v) || cert a b n t u v)))

def batch (i : I) : Bool :=
  allI (fun j => !(decide (rootPair i j)) ||
    (verify (root i) (root j) 4 && verify (root i) (root j) 8))

theorem table : allI batch = true := by decide +kernel
end Klein.Oct
