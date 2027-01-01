import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Integral certificates with no prime-dependent bound. -/
namespace Klein.Family

class Large (p : ℕ) : Prop where
  gt : 7 < p

class Mixed (p : ℕ) : Prop where
  residue : p % 8 = 3 ∨ p % 8 = 5

def smooth (n : ℤ) : Bool := decide (n.natAbs ∣ 210^24)

theorem smooth_mul {a b : ℤ} (h : smooth (a*b) = true) : smooth a = true := by
  simp only [smooth,decide_eq_true_eq,Int.natAbs_mul] at *
  exact dvd_trans (dvd_mul_right _ _) h

variable {p : ℕ} [Fact p.Prime] [Large p]
abbrev F (p : ℕ) := ZMod p

theorem smooth_ne {d : ℤ} (h : smooth d = true) : (d : F p) ≠ 0 := by
  intro b
  have f : Nat.Prime p := Fact.out
  have b' : p ∣ d.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp b))
  have no : p ∣ 210 := f.dvd_of_dvd_pow (dvd_trans b' (of_decide_eq_true h))
  have l : 7 < p := Large.gt
  change p ∣ 2*3*5*7 at no
  simp only [f.dvd_mul] at no
  rcases no with ((u|u)|u)|u <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) u

theorem int_eq {a b : ℤ} (h : a = b ∨ smooth (a-b) = true) :
    (a : F p) = (b : F p) ↔ a = b := by
  rcases h with rfl|h
  · simp
  constructor
  · intro e
    exact False.elim (smooth_ne (p:=p) h (by rw [Int.cast_sub,e,sub_self]))
  · intro e
    rw [e]

theorem two : (2 : F p) ≠ 0 := by
  simpa using smooth_ne (p:=p) (d:=2) (by decide)
theorem four : (4 : F p) ≠ 0 := by
  simpa using smooth_ne (p:=p) (d:=4) (by decide)
theorem eight : (8 : F p) ≠ 0 := by
  simpa using smooth_ne (p:=p) (d:=8) (by decide)
theorem neq48 : (4 : F p) ≠ 8 := by
  intro e
  have q : (4 : F p) = 0 := by linear_combination -e
  exact four q

theorem nonsquare_two [Mixed p] (x : F p) : x^2 ≠ 2 := by
  intro h
  have l : 7 < p := Large.gt
  have b := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mp
    ((isSquare_iff_exists_sq _).2 ⟨x,h.symm⟩)
  have r : p % 8 = 3 ∨ p % 8 = 5 := Mixed.residue
  omega

@[ext] structure Q (R : Type) where
  r : R
  i : R
  j : R
  k : R
  deriving DecidableEq, Repr

namespace Q
omit [Large p]
variable {R : Type} [CommRing R]
def dot (a b : Q R) := a.r*b.r+a.i*b.i+a.j*b.j+a.k*b.k
def N (a : Q R) := dot a a
def sc (s : R) (a : Q R) : Q R := ⟨s*a.r,s*a.i,s*a.j,s*a.k⟩
def cj (a : Q R) : Q R := ⟨a.r,-a.i,-a.j,-a.k⟩
def prod (a b : Q R) : Q R :=
  ⟨a.r*b.r-a.i*b.i-a.j*b.j-a.k*b.k,
   a.r*b.i+a.i*b.r+a.j*b.k-a.k*b.j,
   a.r*b.j-a.i*b.k+a.j*b.r+a.k*b.i,
   a.r*b.k+a.i*b.j-a.j*b.i+a.k*b.r⟩
def e : Q R := ⟨1,0,0,0⟩
def E : Q R := ⟨2,0,0,0⟩

def red (p : ℕ) (a : Q ℤ) : Q (F p) := ⟨a.r,a.i,a.j,a.k⟩

@[simp] theorem red_dot (a b : Q ℤ) :
    dot (red p a) (red p b) = (a.dot b : ℤ) := by simp [red,dot]
@[simp] theorem red_N (a : Q ℤ) :
    (red p a).N = (a.N : ℤ) := red_dot _ _
@[simp] theorem red_sc (t : ℤ) (a : Q ℤ) :
    sc (t : F p) (red p a) = red p (sc t a) := by ext <;> simp [sc,red]
@[simp] theorem red_cj (a : Q ℤ) :
    (red p a).cj = red p a.cj := by ext <;> simp [red,cj]
@[simp] theorem red_prod (a b : Q ℤ) :
    (red p a).prod (red p b) = red p (a.prod b) := by ext <;> simp [red,prod]
@[simp] theorem red_e : red p e = e := by ext <;> simp [red,e]
@[simp] theorem red_E : red p E = E := by ext <;> simp [red,E]

theorem dot_comm (a b : Q R) : a.dot b = b.dot a := by unfold dot; ring
theorem dot_sc (s t : R) (a b : Q R) : (sc s a).dot (sc t b) = s*t*a.dot b := by
  simp only [dot,sc]; ring
theorem N_sc (s : R) (a : Q R) : (sc s a).N = s^2 * a.N := by
  rw [N,dot_sc,sq,N]
theorem dot_prod_l (x a b : Q R) :
    (x.prod a).dot (x.prod b) = x.N * a.dot b := by
  simp only [prod,N,dot]; ring
theorem dot_prod_r (x a b : Q R) :
    (a.prod x).dot (b.prod x) = x.N * a.dot b := by
  simp only [prod,N,dot]; ring
theorem N_prod (a b : Q R) : (a.prod b).N = a.N*b.N := dot_prod_l a b b
theorem sc_mul (s t : R) (a : Q R) : sc s (sc t a) = sc (s*t) a := by
  ext <;> simp [sc,mul_assoc]
@[simp] theorem sc_one (a : Q R) : sc 1 a = a := by ext <;> simp [sc]
@[simp] theorem prod_e (a : Q R) : a.prod e = a := by ext <;> simp [prod,e]
@[simp] theorem e_prod (a : Q R) : e.prod a = a := by ext <;> simp [prod,e]
@[simp] theorem N_E : (E : Q R).N = 4 := by simp [N,dot,E]; ring
@[simp] theorem N_cj (a : Q R) : a.cj.N = a.N := by simp [N,dot,cj]
theorem cj_prod (a : Q R) : a.cj.prod a = sc a.N e := by
  ext <;> simp [cj,prod,N,dot,sc,e] <;> ring
end Q

abbrev V (p : ℕ) := Q (F p)
end Klein.Family
