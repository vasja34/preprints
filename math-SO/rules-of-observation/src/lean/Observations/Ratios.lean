import Std

/-! Positive denominators in an identified infinite scalar ring. -/
namespace Observations.Ratios

structure Pair where
  num : Int
  den : Int
  pos : 0 < den

def Same (x y : Pair) := x.num * y.den = y.num * x.den

def plus (x y : Pair) : Pair :=
  ⟨x.num*y.den + y.num*x.den, x.den*y.den, Int.mul_pos x.pos y.pos⟩
def times (x y : Pair) : Pair :=
  ⟨x.num*y.num, x.den*y.den, Int.mul_pos x.pos y.pos⟩
def integer (a : Int) : Pair := ⟨a,1,by decide⟩

theorem equivalent : Equivalence Same where
  refl _ := rfl
  symm h := Eq.symm h
  trans := by
    intro x y z h k
    apply Int.eq_of_mul_eq_mul_left (a:=y.den) (by have := y.pos; omega)
    unfold Same at h k
    grind

theorem ext {x y z w : Pair} (h : Same x y) (k : Same z w) :
    Same (plus x z) (plus y w) ∧ Same (times x z) (times y w) := by
  simp only [Same,plus,times] at *
  constructor <;> grind

theorem inverse (x : Pair) (h : x.num ≠ 0) :
    ∃ y, Same (times x y) (integer 1) := by
  rcases Int.lt_or_gt_of_ne h with n|p
  · exact ⟨⟨-x.den,-x.num,by omega⟩,by simp [Same,times,integer,Int.mul_neg,Int.mul_comm]⟩
  exact ⟨⟨x.den,x.num,p⟩,by simp [Same,times,integer,Int.mul_comm]⟩

theorem faithful (a b : Int) : Same (integer a) (integer b) ↔ a=b := by
  simp [integer,Same]

theorem determined (x : Pair) : Same (times (integer x.den) x) (integer x.num) := by
  simp [Same,times,integer,Int.mul_comm]

theorem preserves_names (f : Int → Int) (one : f 1 = 1)
    (add : ∀ x y, f (x+y) = f x + f y) (k : Int) : f k=k := by
  have n (d : Nat) : f d = (d:Int) := by
    induction d with
    | zero => have z := add 0 0; simp only [Int.add_zero,Int.natCast_zero] at *; omega
    | succ d h => rw [Int.natCast_succ,add,h,one]
  cases k with
  | ofNat d => exact n d
  | negSucc d =>
    have h := add (Int.negSucc d) (d+1)
    rw [show Int.negSucc d + ((d:Int)+1) = 0 by omega,add,n,one] at h
    have z := n 0
    simp only [Int.natCast_zero] at z
    rw [Int.negSucc_eq] at *
    omega

end Observations.Ratios
