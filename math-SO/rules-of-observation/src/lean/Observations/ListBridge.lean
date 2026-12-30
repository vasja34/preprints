import Observations.Deduction
import Observations.Words

/-! The word presentation and the original binary syntax give exactly
the same derivations on nonempty inputs. None is used only to fold
a list, never as an input to a structural judgement. -/
namespace Observations.Presentation
open Deduction Tables
open Deduction.Term

variable {α : Type}

def letters : Term α → List α
  | .piece a => [a]
  | .add x y => letters x ++ letters y

def sheet (S : α → List α → Prop) (a : α) (x : Term α) := S a (letters x)

def joinMaybe : Option (Term α) → Option (Term α) → Option (Term α)
  | none, z | z, none => z
  | some x, some y => some (add x y)

def read : List α → Option (Term α)
  | [] => none
  | a::s => joinMaybe (some (piece a)) (read s)

def Lift (S : α → List α → Prop) : Option (Term α) → Option (Term α) → Prop
  | none,none => True
  | some x, some y => Derive (sheet S) x y
  | _,_ => False

variable {S : α → List α → Prop} {x y : Term α} {u v w : List α}
variable {p q r s : Option (Term α)}

theorem lift_refl (p : Option (Term α)) : Lift S p p := by
  cases p
  · trivial
  exact Derive.same _

theorem lift_back (h : Lift S p q) : Lift S q p := by
  cases p <;> cases q <;> simp only [Lift] at *
  exact h.back

theorem lift_chain (h : Lift S p q) (g : Lift S q r) : Lift S p r := by
  cases p <;> cases q <;> cases r <;> simp only [Lift] at * <;> try contradiction
  exact h.chain g

theorem lift_pair (h : Lift S p q) (g : Lift S r s) :
    Lift S (joinMaybe p r) (joinMaybe q s) := by
  cases p <;> cases q <;> cases r <;> cases s <;>
    simp only [Lift,joinMaybe] at * <;> try contradiction
  · exact g
  · exact h
  exact (Derive.wrap (.left .hole _) h).chain (Derive.wrap (.right _ .hole) g)

theorem lift_assoc (p q r : Option (Term α)) :
    Lift S (joinMaybe (joinMaybe p q) r) (joinMaybe p (joinMaybe q r)) := by
  cases p <;> cases q <;> cases r <;> first | exact lift_refl _ | exact Derive.base (.group _ _ _)

theorem lift_swap (p q : Option (Term α)) :
    Lift S (joinMaybe p q) (joinMaybe q p) := by
  cases p <;> cases q <;> first | exact lift_refl _ | exact Derive.base (.exchange _ _)

theorem read_append (u v : List α) : Lift S (read (u++v)) (joinMaybe (read u) (read v)) := by
  induction u with
  | nil => exact lift_refl _
  | cons a u ih =>
    exact lift_chain (lift_pair (lift_refl (some (piece a))) ih) (lift_back (lift_assoc _ _ _))

theorem read_term (x : Term α) : Lift S (read (letters x)) (some x) := by
  induction x with
  | piece a => exact lift_refl _
  | add u v i j => exact lift_chain (read_append _ _) (lift_pair i j)

theorem read_order (h : u.Perm v) : Lift S (read u) (read v) := by
  induction h with
  | nil => exact lift_refl _
  | cons a _ i => exact lift_pair (lift_refl (some (piece a))) i
  | swap a b t =>
    exact lift_chain (lift_back (lift_assoc (some (piece b)) (some (piece a)) (read t)))
      (lift_chain (lift_pair (lift_swap _ _) (lift_refl _)) (lift_assoc _ _ _))
  | trans _ _ i j => exact lift_chain i j

theorem read_nonempty (h : u ≠ []) : ∃ x, read u = some x ∧ letters x = u := by
  induction u with
  | nil => contradiction
  | cons a s ih =>
    by_cases e : s = []
    · subst s; exact ⟨piece a,rfl,rfl⟩
    obtain ⟨x,p,g⟩ := ih e
    exact ⟨add (piece a) x,by rw [read,p]; rfl,by rw [letters,g]; rfl⟩

theorem read_path (l : ∀ a w, S a w → w ≠ []) (h : Eqw S u v) : Lift S (read u) (read v) := by
  induction h with
  | order p => exact read_order p
  | @rule a z p =>
    obtain ⟨t,e,b⟩ := read_nonempty (l _ _ p)
    rw [e]
    exact Derive.base (.split (show S a (letters t) from b.symm ▸ p))
  | back _ i => exact lift_back i
  | chain _ _ i j => exact lift_chain i j
  | extra w _ i =>
    exact lift_chain (read_append _ w)
      (lift_chain (lift_pair i (lift_refl _)) (lift_back (read_append _ w)))

theorem wrap_order (c : Context α) (e : Eqw S (letters x) (letters y)) :
    Eqw S (letters (plug x c)) (letters (plug y c)) := by
  induction c with
  | hole => exact e
  | left c z i => exact i.extra _
  | right z c i => exact in_front _ i

theorem list_bridge (l : ∀ a w, S a w → w ≠ []) :
    Derive (sheet S) x y ↔ Eqw S (letters x) (letters y) := by
  constructor
  · intro h
    induction h with
    | base e =>
      cases e with
      | exchange x y => exact Tables.swap _ _
      | group x y z => rw [letters,letters,letters,letters,List.append_assoc]; exact same _
      | split h => exact .rule h
    | same => exact same _
    | back _ i => exact i.back
    | chain _ _ i j => exact i.chain j
    | wrap c _ i => exact wrap_order c i
  intro h
  exact lift_chain (lift_back (read_term x)) (lift_chain (read_path l h) (read_term y))

end Observations.Presentation
