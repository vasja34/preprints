import Std
namespace Ternary

structure State where
  a : Int
  p : Int
  b : Int
  q : Int

def step (v : State) : State :=
  ⟨v.p, v.b - v.q - v.p, v.a - v.p - v.b, v.b⟩
def four (v : State) := step (step (step (step v)))
def eight (v : State) := four (four v)

theorem fourth (x y z t : Int) :
    four ⟨x,y,z,t⟩ =
    ⟨-3*x+4*y+4*z,4*x-11*y-4*t,4*x-11*z+4*t,-4*y+4*z-3*t⟩ := by
  simp [four, step]
  omega

theorem first_channel (x z t : Int) :
    (eight ⟨x,z,z,t⟩).a=41*x-112*z ∧
    (eight ⟨x,z,z,t⟩).q=41*t := by
  simp only [eight,fourth]
  omega

theorem feedback (x z t : Int) (h : t=(eight ⟨x,z,z,t⟩).a) :
    (eight ⟨x,z,z,t⟩).q+2912*z = 1681*(x-z)+z := by
  have a := first_channel x z t
  omega

def advance (v : State) : Nat → State
  | 0 => v
  | n+1 => eight (advance v n)

def coeff (a b : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | n+2 => 194 * coeff a b (n+1) - coeff a b n

theorem double_eight (v : State) :
    (eight (eight v)).a = 194*(eight v).a-v.a ∧
    (eight (eight v)).q = 194*(eight v).q-v.q := by
  cases v
  simp only [eight, fourth]
  omega

theorem all_channels (x z t : Int) (k : Nat) :
    (advance ⟨x,z,z,t⟩ k).a = coeff 1 41 k*x + 2*coeff 0 (-56) k*z ∧
    (advance ⟨x,z,z,t⟩ k).q = coeff 1 41 k*t := by
  let v : State := ⟨x,z,z,t⟩
  let P := fun k => (advance v k).a = coeff 1 41 k*x + 2*coeff 0 (-56) k*z ∧
                        (advance v k).q = coeff 1 41 k*t
  have h : ∀ n : Nat, P n ∧ P (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [P,v,advance,coeff]
      · have e := first_channel x z t
        simp only [P,v,advance,coeff]
        omega
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h0 := ih.1
      have h1 := ih.2
      have e := double_eight (advance v n)
      simp only [P,advance,coeff] at h0 h1 ⊢
      grind
  exact (h k).1

theorem corrected_strip (x z t : Int) (k : Nat)
    (feedbackEq : t = (advance ⟨x,z,z,t⟩ k).a) :
    let a := coeff 1 41 k
    let b := coeff 0 (-56) k
    (advance ⟨x,z,z,t⟩ k).q + (1-a*a-2*a*b)*z = a*a*(x-z)+z := by
  have h := all_channels x z t k
  dsimp only
  rw [h.2,feedbackEq,h.1]
  grind


theorem unique_return (x z : Int) (k : Nat) :
    ∃ t : Int, t = (advance ⟨x,z,z,t⟩ k).a ∧
      ∀ y : Int, y = (advance ⟨x,z,z,y⟩ k).a → y = t := by
  refine ⟨coeff 1 41 k*x + 2*coeff 0 (-56) k*z, ?_, ?_⟩
  · exact (all_channels x z _ k).1.symm
  · intro y h
    exact h.trans (all_channels x z y k).1

theorem shifted_digit (u g z t : Int) (k : Nat)
    (h : t = (advance ⟨2*u*g+z,z,z,t⟩ k).a) :
    let a := coeff 1 41 k
    let b := coeff 0 (-56) k
    (advance ⟨2*u*g+z,z,z,t⟩ k).q + (1-a*a-2*a*b)*z = 2*a*a*u*g+z := by
  have m := corrected_strip (2*u*g+z) z t k h
  dsimp only at m ⊢
  grind

structure Port where
  a : Int
  p : Int
  b : Int
  q : Int
  da : Int
  dp : Int
  db : Int
  dq : Int

def plus (x y : Port) : Port :=
  ⟨x.a+y.a,x.p+y.p,x.b+y.b,x.q+y.q,x.da+y.da,x.dp+y.dp,x.db+y.db,x.dq+y.dq⟩

def zero : Port := ⟨0,0,0,0,0,0,0,0⟩

def jetStep (v : Port) : Port :=
  ⟨v.p,v.b-v.q-v.p,v.a-v.p-v.b,v.b,
    v.dp,v.db+v.b-v.dq-v.dp,v.da+v.a-v.dp-v.db,v.db⟩

def run : Nat → Port → Port
  | 0,x => x
  | n+1,x => jetStep (run n x)

def total : List Port → Port
  | [] => zero
  | a::l => plus a (total l)

theorem step_plus (x y : Port) : jetStep (plus x y) = plus (jetStep x) (jetStep y) := by
  simp [jetStep,plus]
  omega

theorem step_total (l : List Port) : total (l.map jetStep) = jetStep (total l) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,total,ih,step_plus]

theorem all_steps (l : List Port) (n : Nat) : total (l.map (run n)) = run n (total l) := by
  induction n with
  | zero =>
    have h : run 0 = id := by funext v; rfl
    rw [h,List.map_id]
    rfl
  | succ n ih =>
    have h : run (n+1) = jetStep ∘ run n := by funext v; rfl
    rw [h,← List.map_map,step_total,ih]
    rfl

theorem run_zero (n : Nat) : run n zero = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih]; rfl

theorem cancel (l : List Port) (h : total l = zero) (n : Nat) :
    total (l.map (run n)) = zero := by rw [all_steps,h,run_zero]

theorem return_linear (f d a b da db q : Int)
    (h : a+b=f) (j : da+db=d+q) : a+b=f ∧ da+db-q=d := by omega

theorem rectangle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ b)) = (a ^^ c) ∧
    ((a ^^ d) ^^ (c ^^ d)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide


def opposite (x : Port) : Port :=
  ⟨-x.a,-x.p,-x.b,-x.q,-x.da,-x.dp,-x.db,-x.dq⟩

theorem compensate (l : List Port) (n : Nat) :
    total ((opposite (total l) :: l).map (run n)) = zero := by
  apply cancel
  simp [total, plus, opposite, zero]
  omega

theorem shifted_rows (f d q a b da db : Int)
    (h : a+b=f) (j : da+db=d+q) :
    a+b=f ∧ da+db-q=d ∧ (da+db-q)*2+f=d*2+f := by omega
end Ternary
#print axioms Ternary.all_channels
#print axioms Ternary.corrected_strip
#print axioms Ternary.unique_return
#print axioms Ternary.cancel
