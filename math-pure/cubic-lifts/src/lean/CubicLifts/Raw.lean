module

/-! Kernel-reduced finite certificates. Each word consists of triples of
nine-bit fields, least significant field first. In order, a triple records
a positive representative of a slope pair and two abscissae. -/

@[expose] public section
namespace CubicLifts.Raw

def hit (p a b m x : Nat) : Bool :=
  let d := 3*x*x+a
  d*d % p == (4*m*m*(x*x*x+a*x+b)) % p

def pairs (p a b : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, lo, w =>
    let m := w % 512
    let x := w / 512 % 512
    let y := w / 262144 % 512
    decide (lo < m) && decide (2*m < p) && decide (x < p) && decide (y < p) && (x != y) &&
      hit p a b m x && hit p a b m y && pairs p a b n m (w / 134217728)

def model (p g i : Nat) : Nat × Nat :=
  if i < 2*p then
    let r := g ^ (i%2)
    (r*r*(i/2),r*r*r*(i/2))
  else if i < 2*p+4 then (g^(i-2*p),0) else (0,g^(i-(2*p+4)))

def entry (p g i w : Nat) : Bool :=
  let c := model p g i
  let a := c.1
  let b := c.2
  ((4*a*a*a+27*b*b)%p == 0) || pairs p a b ((p+42)/43) 0 w

def rows (p g : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, w::ws => entry p g i w && rows p g (i+1) ws

def powers (p g : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, w => ((g^(w%512))%p == n+1) && powers p g n (w/512)

def valid (p g t : Nat) (ws : List Nat) : Bool :=
  (ws.length == 2*p+10) && powers p g (p-1) t && rows p g 0 ws

def covered (p : Nat) : Prop := ∃ (g t : Nat) (ws : List Nat), valid p g t ws = true

end CubicLifts.Raw
