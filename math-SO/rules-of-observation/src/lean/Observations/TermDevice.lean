import Observations.Displays

/-! Three rows on one unchanging device. Selectors are part of the
access rule. A reply offers no individual marks or object names. -/
namespace Observations.Trials
open Signed Signed.Term

inductive Handle where
  | lp | lm | mp | mm | rp | rm
  deriving DecidableEq, Repr

open Handle
abbrev Reply := Bool × Bool × Bool

structure Device where
  coeff : Term
  left : Term
  mid : Term
  right : Term

def Legal (s : Device) := ¬s.coeff ≃ₛ c ∧ ¬s.left ≃ₛ s.mid ∧
    ¬s.mid ≃ₛ s.right ∧ ¬s.left ≃ₛ s.right

def product (d x y : Term) := act d (act x y)

def output (s : Device) : Handle → Term
  | lp => product s.coeff a a ◇ s.left
  | lm => product (mirror s.coeff) a a ◇ s.left
  | mp => product s.coeff (a ◇ a) a ◇ s.mid
  | mm => product (mirror s.coeff) (a ◇ a) a ◇ s.mid
  | rp => product s.coeff a a ◇ s.right
  | rm => product (mirror s.coeff) a a ◇ s.right

def record (s : Device) (q : Term → Bool) : Reply :=
  (xor (q (output s lp)) (q (output s lm)), xor (q (output s mp)) (q (output s mm)),
   xor (q (output s rp)) (q (output s rm)))

def Even (z : Reply) := xor (xor z.1 z.2.1) z.2.2 = false
def Law (s : Device) := ∀ q : Term → Bool, Sound q → Even (record s q)

def point (x : Term) (y : Term) := decide (normal x = normal y)
def written (s : Device) (p : Term) := record s (point p)
def query (s : Device) (h : Handle) := written s (output s h)

def quiet : Reply := (false,false,false)
def lr : Reply := (true,false,true)
def lmHit : Reply := (true,true,false)
def mr : Reply := (false,true,true)

def route (ask : Handle → Reply) : Bool :=
  let mid := ask mp
  if mid = lmHit then decide (ask rp = lr)
  else if mid = mr then decide (ask lp = lr)
  else false

def dd (s : Device) := weight s.coeff
def uu (s : Device) := weight s.left
def vv (s : Device) := weight s.mid
def ww (s : Device) := weight s.right

def loc (s : Device) : Handle → Int
  | lp => uu s + dd s
  | lm => uu s - dd s
  | mp => vv s + 2*dd s
  | mm => vv s - 2*dd s
  | rp => ww s + dd s
  | rm => ww s - dd s

def Aligned (s : Device) :=
  (uu s = vv s + dd s ∧ ww s = vv s - dd s) ∨
  (uu s = vv s - dd s ∧ ww s = vv s + dd s)

def meets (x y : Int) := decide (x=y)

theorem meets_yes (x y : Int) : meets x y = true ↔ x=y := by simp [meets]
theorem meets_no (x y : Int) : meets x y = false ↔ x≠y := by simp [meets]

def hits (s : Device) (p : Int) : Reply :=
  (meets p (loc s lp) || meets p (loc s lm),meets p (loc s mp) || meets p (loc s mm),
   meets p (loc s rp) || meets p (loc s rm))

variable {s : Device}

theorem sign_rules (s : Device) : Legal s ↔ dd s ≠ 0 ∧ uu s ≠ vv s ∧
    vv s ≠ ww s ∧ uu s ≠ ww s := by
  simp only [Legal,weight_iff,dd,uu,vv,ww,weight,ne_eq]

theorem location (s : Device) (h : Handle) : weight (output s h) = loc s h := by
  cases h <;> simp only [output,product,weight,translate_action,reflected,loc,uu,vv,ww,dd] <;> omega

theorem cut_point (x : Term) : Sound (point x) := by
  intro y z g
  simp only [point,(normal_iff _ _).mp g]

theorem one_end {x y : Term} (z : Term) (p : weight x ≠ weight y) :
    xor (point z x) (point z y) =
      (decide (weight z=weight x) || decide (weight z=weight y)) := by
  have e (u : Term) : point z u = decide (weight z = weight u) := by
    simp only [point,← weight_iff,normal_iff]
  rw [e,e]
  by_cases i : weight z = weight x
  · simp [i,p]
  simp [i]

theorem table (h : Legal s) (p : Term) : written s p = hits s (weight p) := by
  have z := (sign_rules s).mp h
  rw [written,record,one_end,one_end,one_end] <;> simp only [hits,location,loc] <;> first | rfl | omega

theorem incidence (h : Legal s) (g : Handle) : query s g = hits s (loc s g) := by
  rw [query,table h,location]

end Observations.Trials
