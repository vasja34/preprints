module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.ModularLattice

@[expose] public section
namespace SmithLayers
namespace Marked
open Finset
variable {P J M : Type*} [Lattice P] [OrderBot P] [IsModularLattice P]
  [Fintype J] [AddCommMonoid M]

/-- A common marked step, its pure images, and the cost of one more layer.
    A coordinate may itself be an entire block of the original arity. -/
structure Layers (P M : Type*) [Lattice P] [OrderBot P] [AddCommMonoid M] where
  mark : P
  level : ℕ → P
  floorAt : ℕ → P
  mass : M
  length : P → P → M
  pureAt : ∀ n, mark ⊓ floorAt n = level n
  origin : level 0 = mark
  down : Antitone level
  intersect : ∀ U V, length U V = length U (U ⊓ V)
  same : ∀ U, length U U = 0
  chain : ∀ {U V W}, W ≤ V → V ≤ U → length U W = length U V + length V W
  step : ∀ j, length (level j) (level (j+1)) = mass

variable (l : Layers P M)

omit [IsModularLattice P] in
theorem cost (j : ℕ) : l.length l.mark (l.level j) = j • l.mass := by
  induction j with
  | zero => rw [l.origin,l.same,zero_nsmul]
  | succ j ih =>
    have h : l.level j ≤ l.mark := l.origin ▸ l.down (Nat.zero_le j)
    rw [l.chain (l.down (Nat.le_succ j)) h,ih,l.step,succ_nsmul]

theorem truncate (e n : ℕ) :
    l.length l.mark (l.level e ⊔ l.floorAt n) = min n e • l.mass := by
  have h : l.level e ≤ l.mark := l.origin ▸ l.down (Nat.zero_le e)
  rw [l.intersect,sup_comm,← inf_sup_assoc_of_le _ h,l.pureAt]
  rcases le_total n e with b | b
  · rw [min_eq_left b,sup_eq_left.mpr (l.down b),cost]
  · rw [min_eq_right b,sup_eq_right.mpr (l.down b),cost]

/-- Intervals on a finite power split at any one output. The law is only
    required on coordinate subobjects. The frame gives the images of the
    actual two marks and the floor after a common change of coordinates. -/
structure Frame (l : Layers P M) (J : Type*) [Fintype J] (Q : Type*) [SemilatticeSup Q] where
  length : Q → Q → M
  box : (J → P) → Q
  split : ∀ X Y, length (box X) (box Y) = ∑ i, l.length (X i) (Y i)
  join : ∀ X Y, box X ⊔ box Y = box (X ⊔ Y)
  before : J → P
  after : J → P
  support : J → Prop
  exponent : J → ℕ
  upper : ∀ i, support i → before i = l.mark
  lower : ∀ i, support i → after i = l.level (exponent i)
  empty : ∀ i, ¬ support i → before i = ⊥

variable {l} {Q : Type*} [SemilatticeSup Q] (w : Frame l J Q)

omit [IsModularLattice P] in
theorem absent (V : P) : l.length ⊥ V = 0 := by rw [l.intersect,bot_inf_eq,l.same]

omit [Fintype J] in
theorem times_sum (s : Finset J) (e : J → ℕ) (h : M) :
    (∑ i ∈ s, e i) • h = ∑ i ∈ s, (e i • h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s v ih => rw [sum_insert v,sum_insert v,add_nsmul,ih]

omit [IsModularLattice P] in
theorem full [DecidablePred w.support] :
    w.length (w.box w.before) (w.box w.after) =
      (∑ i ∈ univ.filter w.support, w.exponent i) • l.mass := by
  rw [w.split,times_sum,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · rename_i a
    rw [w.upper i a,w.lower i a,cost]
  · rename_i a
    rw [w.empty i a,absent]

theorem thickened [DecidablePred w.support] (n : ℕ) :
    w.length (w.box w.before) (w.box w.after ⊔ w.box (fun _ => l.floorAt n)) =
      (∑ i ∈ univ.filter w.support, min n (w.exponent i)) • l.mass := by
  rw [w.join,w.split,times_sum,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · rename_i a
    rw [w.upper i a,Pi.sup_apply,w.lower i a,truncate]
  · rename_i a
    rw [w.empty i a,absent]

end Marked
end SmithLayers
