import Std

/- Structural judgement with an arbitrary local sheet, on nonempty expressions. -/
namespace Observations.Deduction
inductive Term (α : Type) where
  | piece (a : α)
  | add (x y : Term α)
open Term
variable {α : Type} {S : α → Term α → Prop}

inductive Context (α : Type) where
  | hole
  | left (rest : Context α) (fixed : Term α)
  | right (fixed : Term α) (rest : Context α)

def plug (x : Term α) : Context α → Term α
  | .hole => x
  | .left c z => add (plug x c) z
  | .right z c => add z (plug x c)

def nest (inner : Context α) : Context α → Context α
  | .hole => inner
  | .left c z => .left (nest inner c) z
  | .right z c => .right z (nest inner c)

theorem plug_nest (x : Term α) (i o : Context α) :
    plug x (nest i o) = plug (plug x i) o := by
  induction o with
  | hole => rfl
  | left c z ih => exact congrArg (fun a => add a z) ih
  | right z c ih => exact congrArg (add z) ih

inductive Root (R : α → Term α → Prop) : Term α → Term α → Prop where
  | exchange (x y) : Root R (add x y) (add y x)
  | group (x y z) : Root R (add (add x y) z) (add x (add y z))
  | split {a y} : R a y → Root R (piece a) y

inductive Derive (R : α → Term α → Prop) : Term α → Term α → Prop where
  | base {x y} : Root R x y → Derive R x y
  | same (x) : Derive R x x
  | back {x y} : Derive R x y → Derive R y x
  | chain {x y z} : Derive R x y → Derive R y z → Derive R x z
  | wrap {x y} (c : Context α) : Derive R x y → Derive R (plug x c) (plug y c)

inductive Move (R : α → Term α → Prop) : Term α → Term α → Prop where
  | forward {x y} (c : Context α) : Root R x y → Move R (plug x c) (plug y c)
  | reverse {x y} (c : Context α) : Root R x y → Move R (plug y c) (plug x c)

inductive Path (R : α → Term α → Prop) : Term α → Term α → Prop where
  | stop (x) : Path R x x
  | step {x y z} : Move R x y → Path R y z → Path R x z

variable {x y z : Term α}
theorem turn (h : Move S x y) : Move S y x := by
  cases h with
  | forward c p => exact .reverse c p
  | reverse c p => exact .forward c p

theorem append (p : Path S x y) (q : Path S y z) : Path S x z := by
  induction p with
  | stop => exact q
  | step e _ ih => exact .step e (ih q)

theorem reverse_path (h : Path S x y) : Path S y x := by
  induction h with
  | stop => exact .stop _
  | step e _ ih => exact append ih (.step (turn e) (.stop _))

theorem move_inside (h : Move S x y) (c : Context α) :
    Move S (plug x c) (plug y c) := by
  cases h with
  | forward i p =>
    rw [← plug_nest, ← plug_nest]
    exact .forward _ p
  | reverse i p =>
    rw [← plug_nest, ← plug_nest]
    exact .reverse _ p

theorem path_inside (h : Path S x y) (c : Context α) :
    Path S (plug x c) (plug y c) := by
  induction h with
  | stop => exact .stop _
  | step e _ ih => exact .step (move_inside e c) ih

theorem adequacy : Derive S x y ↔ Path S x y := by
  constructor
  · intro d
    induction d with
    | base e => exact .step (.forward .hole e) (.stop _)
    | same => exact .stop _
    | back _ ih => exact reverse_path ih
    | chain _ _ i j => exact append i j
    | wrap c _ ih => exact path_inside ih c
  · intro p
    induction p with
    | stop => exact .same _
    | step m _ ih =>
      cases m with
      | forward c e => exact .chain (.wrap c (.base e)) ih
      | reverse c e => exact .chain (.back (.wrap c (.base e))) ih

def Invariant (R : α → Term α → Prop) (q : Term α → Prop) :=
  ∀ {u v}, Move R u v → (q u ↔ q v)

theorem reads_along (q : Term α → Prop) (h : Invariant S q) (p : Path S x y) :
    q x ↔ q y := by
  induction p with
  | stop => exact Iff.rfl
  | step e _ ih => exact Iff.trans (h e) ih

theorem separation : Derive S x y ↔
    ∀ q : Term α → Prop, Invariant S q → (q x ↔ q y) := by
  constructor
  · exact fun d q h => reads_along q h (adequacy.mp d)
  · intro r
    have i : Invariant S (Path S x) := by
      intro u v m
      exact ⟨fun p => append p (.step m (.stop _)),
        fun p => append p (.step (turn m) (.stop _))⟩
    exact adequacy.mpr ((r _ i).mp (.stop _))

def Stable (R : Term α → Term α → Prop) :=
  ∀ {u v}, R u v → ∀ w, R (add u w) (add v w) ∧ R (add w u) (add w v)

def After (R : Term α → Term α → Prop) (u v : Term α) :=
  ∀ c, R (plug u c) (plug v c)

theorem after_stable (R : Term α → Term α → Prop) : Stable (After R) := by
  intro u v h w
  constructor
  · intro c
    have i := h (nest (.left .hole w) c)
    rw [plug_nest,plug_nest] at i
    exact i
  · intro c
    have i := h (nest (.right w .hole) c)
    rw [plug_nest,plug_nest] at i
    exact i

theorem after_inside {R : Term α → Term α → Prop} (h : After R x y) : R x y :=
  h .hole

theorem largest {R J : Term α → Term α → Prop} (s : Stable J)
    (e : ∀ {u v}, J u v → R u v) (p : J x y) : After R x y := by
  have k (c : Context α) : J (plug x c) (plug y c) := by
    induction c with
    | hole => exact p
    | left _ w ih => exact (s ih w).1
    | right w _ ih => exact (s ih w).2
  exact fun c => e (k c)

end Observations.Deduction
