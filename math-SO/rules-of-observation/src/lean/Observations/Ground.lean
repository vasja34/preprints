import Observations.SignedSheet

/-! A ground formula has no variable ranging over unknown assemblies.
The names in reports are independent. Reuse one function at each name. -/
namespace Observations.Ground
open Signed

inductive Expr where
  | given (x : Term)
  | join (x y : Expr)
  | bar (x : Expr)
  | use (p x : Expr)
  | product (unitA : Bool) (x y : Expr)

def expand : Expr → Term
  | .given x => x
  | .join x y => expand x ◇ expand y
  | .bar x => mirror (expand x)
  | .use p x => act (expand p) (expand x)
  | .product true x y => act (expand x) (expand y)
  | .product false x y => mirror (act (expand x) (expand y))

abbrev Tests := Nat → Term → Bool
abbrev Box := Nat × Form

def ValidTests (f : Tests) := ∀ n x y, x ≃ₛ y → f n x = f n y

inductive Formula where
  | truth
  | structural (x y : Expr)
  | report (n : Nat) (x : Expr)
  | neg (p : Formula)
  | both (p q : Formula)

def valueOf (f : Tests) : Formula → Bool
  | .truth => true
  | .structural x y => decide (normal (expand x) = normal (expand y))
  | .report n x => f n (expand x)
  | .neg p => !(valueOf f p)
  | .both p q => valueOf f p && valueOf f q

def sameValue (p q : Formula) :=
  Formula.both (.neg (.both p (.neg q))) (.neg (.both (.neg p) q))

theorem same_value (p q : Formula) (f : Tests) :
    valueOf f (sameValue p q) = true ↔ valueOf f p = valueOf f q := by
  simp only [sameValue,valueOf]
  cases valueOf f p <;> cases valueOf f q <;> decide

theorem structural_decision (x y : Expr) (f : Tests) :
    valueOf f (.structural x y) = true ↔ expand x ≃ₛ expand y := by
  rw [valueOf,decide_eq_true_eq,normal_iff]

def premise : List Formula → Formula
  | [] => .truth
  | p :: ps => .both p (premise ps)

theorem premise_iff (ps : List Formula) (f : Tests) :
    valueOf f (premise ps) = true ↔ ∀ p ∈ ps, valueOf f p = true := by
  induction ps <;> simp_all [premise,valueOf]

def used : Formula → List Box
  | .truth | .structural _ _ => []
  | .report n x => [(n,normal (expand x))]
  | .neg p => used p
  | .both p q => used p ++ used q

def distinct : List Box → List Box
  | [] => []
  | a :: s => if a ∈ distinct s then distinct s else a :: distinct s

theorem distinct_mem (b : Box) (s : List Box) : b ∈ distinct s ↔ b ∈ s := by
  induction s with
  | nil => simp [distinct]
  | cons a s i =>
    rw [distinct]
    split
    · rename_i h
      by_cases e : b = a
      · subst b; simp [h]
      simp [i,e]
    simp [i]

theorem distinct_keys (s : List Box) : (distinct s).Nodup := by
  induction s with
  | nil => simp [distinct]
  | cons a s i => rw [distinct]; split <;> simp_all

def boxes (p q : Formula) := distinct (used p ++ used q)
def extend (b : List Box) : Tests := fun n t => decide ((n,normal t) ∈ b)
def restrictTo (f : Tests) (s : List Box) := s.filter fun k => f k.1 (showForm k.2)

theorem total_extension (s : List Box) : ValidTests (extend s) := by
  intro n x y e
  rw [extend,extend,(normal_iff _ _).mp e]

theorem faithful_on (f : Tests) (g : ValidTests f) (s : List Box) (p : Formula)
    (h : ∀ k ∈ used p, k ∈ s) :
    valueOf (extend (restrictTo f s)) p = valueOf f p := by
  induction p with
  | truth | structural => rfl
  | report n x =>
    have e := h (n,normal (expand x)) (by simp [used])
    simp [valueOf,extend,restrictTo,e,← g n _ _ (reduces (expand x))]
  | neg _ i => simp only [valueOf,i h]
  | both _ _ i j =>
    rw [valueOf,valueOf,i (fun k u => h k (List.mem_append_left _ u)),
      j (fun k u => h k (List.mem_append_right _ u))]

def fillings : List Box → List (List Box)
  | [] => [[]]
  | a :: s =>
    let u := fillings s
    u ++ u.map (a :: ·)

theorem trials (s : List Box) : (fillings s).length = 2^s.length := by
  induction s with
  | nil => rfl
  | cons a s i =>
    rw [fillings,List.length_append,List.length_map,List.length_cons,Nat.pow_succ,i]
    omega

theorem covers_filling (f : Tests) (s : List Box) : restrictTo f s ∈ fillings s := by
  induction s with
  | nil => simp [restrictTo,fillings]
  | cons a s i =>
    rw [fillings]
    unfold restrictTo at *
    cases e : f a.1 (showForm a.2) <;> simp [e,i]

end Observations.Ground
