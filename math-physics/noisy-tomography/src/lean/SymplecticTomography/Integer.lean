import SymplecticTomography.Scale

/-! Finite arithmetic for a fixed energy list. Computations use integers,
including the comparisons after clearing all positive denominators. -/
open Matrix
namespace SymplecticTomography.Certificate.IntegerTest

abbrev Table (r c : ℕ) := Matrix (Fin r) (Fin c) ℤ
abbrev Row (n : ℕ) := Fin n → ℤ

structure Rounding where
  a : ℤ
  b : ℤ
  c : ℤ

structure Data (g n d : ℕ) where
  labels : List (List ℤ)
  negative : List (List ℤ)
  numerator : List (List ℤ)
  denominator : ℤ
  raw : Rounding
  unit : Rounding

variable {g n d p : ℕ}

def entry (L : List (List ℤ)) (i j : ℕ) : ℤ := ((L[i]?).getD [])[j]?.getD 0
def table (L : List (List ℤ)) : Table n d :=
  Matrix.of fun i j => entry L i.val j.val

def grid (g n : ℕ) (L : List (List ℤ)) (i : Fin n) : Grid (Phase (Fin g)) :=
  Sum.elim (fun a => entry L i.val a.val) (fun a => entry L i.val (g + a.val))

noncomputable def design (g n : ℕ) (L : List (List ℤ)) :=
  fun i => realLabel (grid g n L i)

def zsum (v : Row n) := (List.ofFn v).sum
def allFin (n : ℕ) (f : Fin n → Bool) := (List.ofFn f).all id
def mul (A : Table n p) (B : Table p d) : Table n d :=
  Matrix.of fun i j => zsum fun k => A i k * B k j
def ztrace (A : Table n n) := zsum fun i => A i i
def zsquares (A : Table n n) := zsum fun i => zsum fun j => A i j ^ 2
def same (A B : Table n d) := allFin n fun i => allFin d fun j => A i j == B i j
def negDiag (A : Table d d) := allFin d fun i => allFin d fun j =>
  if i = j then decide (A i j < 0) else A i j == 0
def zweight (w : Row n) (A : Table n n) : Table n n :=
  Matrix.of fun i j => w i * A i j * w j
def weight (v : Fin n → Grid (Phase (Fin g))) (i : Fin n) :=
  zsum fun k : Fin g => v i (.inl k) ^ 2 + v i (.inr k) ^ 2

def skew (v : Fin n → Grid (Phase (Fin g))) : Table n n :=
  Matrix.of fun i j => (zsum fun k : Fin g =>
    v i (.inr k) * v j (.inl k) - v i (.inl k) * v j (.inr k)) ^ 2

def plain (v : Fin n → Grid (Phase (Fin g))) : Table n n :=
  Matrix.of fun i j => (zsum fun k : Fin g =>
    v i (.inl k) * v j (.inl k) + v i (.inr k) * v j (.inr k)) ^ 2

def rounding (f r a b : ℤ) (w : Rounding) : Bool :=
  decide (0 ≤ w.a) && decide (0 ≤ w.b) && decide (0 ≤ w.c) &&
  decide (a * 1000000^2 ≤ (w.a * f)^2) &&
  decide (b * 1000000000000^2 ≤ (w.b * f)^2) &&
  decide (r * w.b ≤ w.c^2 * f)

def shape (r c : ℕ) (L : List (List ℤ)) :=
  L.length == r && L.all (fun row => row.length == c)

def check (D : Data g n d) :=
  let v := grid g n D.labels
  let T : Table d n := table D.negative
  let P : Table n n := table D.numerator
  let f := D.denominator
  let w := weight v
  let S := skew v
  let Z := mul P (plain v)
  let r := -(g : ℤ) * f - ztrace Z
  let A := mul Z P
  d == g*(g+1) && n == d+1 && decide (0 < f) &&
  allFin n (fun i => decide (0 < w i)) &&
  negDiag (mul (mul T S) Tᵀ) && same P Pᵀ &&
  same (mul S P) (Matrix.of fun i j => if i = j then f else 0) &&
  rounding f r (ztrace A) (zsquares P) D.raw &&
  rounding f r (ztrace (zweight w A)) (zsquares (zweight w P)) D.unit &&
  shape n (2*g) D.labels && shape d n D.negative && shape n n D.numerator

end SymplecticTomography.Certificate.IntegerTest
