module

public import SmithLayers.Completion
public import SmithLayers.Density
public import SmithLayers.Work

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

def represented (h : Arithmetic D) (X : Input D J) : Covered D p J :=
  ⟨value p X,value_closed h p X,fun n => ⟨add X (level D p J n),by rw [value_add h,level_value h]⟩⟩

theorem compatible (n : ℕ) : record p X Y n ≤ record p X Y (n+1) := by
  rw [record,record,Finset.sum_range_succ]
  exact le_add_right le_rfl

include h g

theorem projection_criterion : f.tests p ↔ f.indices p :=
  (equivalent h p g f).symm.trans (detects h p g f)

include a in
theorem extends_push : send p f h g a (represented p h X) = represented p g (f.push X) := by
  apply ext_stage
  intro n
  have eq : value p (add X (level D p J n)) = stage p (represented p h X) n := by
    rw [value_add h,level_value h]
    rfl
  rw [← respects h p g f a _ n _ eq, add_push, value_add g, level_push,level_value g]
  rfl

end Strict

end SmithLayers.Observer
