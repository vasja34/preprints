module

public import SmithLayers.Comparison

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

namespace Strict
variable {D E : Data} (h : Arithmetic D) (p : Nat.Primes) (g : Arithmetic E) (f : Strict D E)
  (a : f.agrees p) {J : Type} [Fintype J] [DecidableEq J] (X Y : Input D J)

def indices (p : Nat.Primes) : Prop :=
  ∀ {A : Type} [Fintype A] (X Y : Input D A), (D.T p).rel (value p X) (value p Y) =
    (E.T p).rel (value p (f.push X)) (value p (f.push Y))

def level (D : Data) (p : Nat.Primes) (J : Type) [DecidableEq J] [Fintype J] (n : ℕ) :
    Input D J := ⟨J,mulId J ((p.val : ℤ) ^ n),⊤⟩

omit [Fintype J] [DecidableEq J] in
theorem add_push : f.push (add X Y) = add (f.push X) (f.push Y) := by
  unfold push add
  dsimp
  rw [f.direct]

theorem level_push (n : ℕ) : f.push (level D p J n) = level E p J n := by
  unfold push level
  dsimp
  rw [f.top]

theorem advance_push : f.push (advance p X) = advance p (f.push X) := by
  unfold push advance
  dsimp
  rw [f.solve,f.top]

theorem iter_push (i : ℕ) :
    f.push ((advance p)^[i] X) = (advance p)^[i] (f.push X) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',advance_push,ih]

include h in
theorem level_value (n : ℕ) : value p (level D p J n) = floorAt D p J n := by
  unfold value level
  dsimp
  rw [sp_top h,step_floor h]

include a

theorem read_transfer (i : ℕ) : row p X i = row p (f.push X) i := by
  rw [row,row,← iter_push]
  exact a _ _

theorem record_transfer (n : ℕ) : record p X Y n = record p (f.push X) (f.push Y) n := by
  unfold record due
  apply Finset.sum_congr rfl
  intro i _
  rw [read_transfer p f a (add X Y),read_transfer p f a Y,add_push]

include h g

omit [DecidableEq J] in
theorem transfer :
    (D.T p).rel (value p X) (value p Y) = (E.T p).rel (value p (f.push X)) (value p (f.push Y)) := by
  classical
  rw [limit h,limit g]
  exact iSup_congr (record_transfer p f a X Y)

omit a in
theorem detects : f.agrees p ↔ f.indices p := by
  refine ⟨fun e _ _ X Y => transfer h p g f e X Y,?_⟩
  intro e A B _ _ t S
  classical
  have c := e (⟨A,t,S⟩ : Input D B) (level D p B 1)
  rw [level_push,level_value h,level_value g] at c
  rw [first h,first g]
  exact c

omit [DecidableEq J] in
theorem forward (e : value p X ≤ value p Y) :
    value p (f.push X) ≤ value p (f.push Y) := by
  exact (E.T p).strict ((transfer h p g f a X Y).symm.trans ((D.T p).rel_eq_zero_of_le e))

omit [DecidableEq J] in
theorem independent (e : value p X = value p Y) :
    value p (f.push X) = value p (f.push Y) :=
  le_antisymm (forward h p g f a _ _ e.le) (forward h p g f a _ _ e.ge)

end Strict

end SmithLayers.Observer
