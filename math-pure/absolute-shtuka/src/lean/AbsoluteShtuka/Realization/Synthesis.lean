module

public import AbsoluteShtuka.Realization.Orbit

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization
open AbsoluteShtuka.Ranks ArithmeticProofFramework AbsoluteShtuka.Realization.Stream
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric RingHomInvPair.of_ringEquiv

def sigma (p : Nat.Primes) : AlgebraicClosureZMod p ≃+* AlgebraicClosureZMod p :=
  have : Fact p.val.Prime := ⟨p.property⟩
  frobeniusEquiv (AlgebraicClosureZMod p) p.val

theorem power (p : Nat.Primes) (a : AlgebraicClosureZMod p) : sigma p a = a ^ p.val := rfl

variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {ι : Type} [Fintype ι]

abbrev Space (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := Stream (sigma p) (A.res p).M.W

def operator (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : Space A p → Space A p :=
  (shift (sigma p) (A.res p).M.W).toLinearMap.toFun

theorem semilinear (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    Function.Bijective (operator A p) ∧
    (∀ x y, operator A p (x+y) = operator A p x + operator A p y) ∧
    (∀ a : AlgebraicClosureZMod p, ∀ x, operator A p (a • x) = a ^ p.val • operator A p x) :=
  ⟨(shift (sigma p) _).toEquiv.bijective, fun _ _ => rfl,
   fun a x => (shift (sigma p) (A.res p).M.W).map_smul' a x⟩

def baseRow (x : C A p ι) := (realize x).val

theorem base_faithful : Function.Injective (baseRow (A:=A) (p:=p) (ι:=ι)) := by
  intro x y e
  exact (iso_real (A:=A) (p:=p) (ι:=ι)).injective (Subtype.ext e)

def lift (h : FixedRanks A) (x : C A p ι) : Submodule (AlgebraicClosureZMod p) (ι → Space A p) :=
  present (sigma p) baseRow (phi h p ι) x

variable (h : FixedRanks A)
theorem lift_inj : Function.Injective (lift (p:=p) (ι:=ι) h) :=
  faithful (sigma p) _ _ base_faithful

theorem at_zero (x : C A p ι) (v : ι → (A.res p).M.W) :
    v ∈ (realize x).val ↔ ∃ z ∈ lift h x, (fun i => atTime (z i) 0) = v := by
  have e := eval_exact (sigma p) (fun n : ℤ => baseRow ((phi h p ι ^ n) x)) 0 v
  rw [zpow_zero, Equiv.Perm.one_apply] at e
  exact e

theorem intertwine (x : C A p ι) (z : ι → Space A p) :
    (fun i => operator A p (z i)) ∈ lift h (phi h p ι x) ↔ z ∈ lift h x :=
  vector_action _ _ _ _ _

#print axioms power
#print axioms semilinear
#print axioms base_faithful
#print axioms lift_inj
#print axioms at_zero
#print axioms intertwine
end AbsoluteShtuka.Realization
