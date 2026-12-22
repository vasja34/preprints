module

public import UnaryHeights.Rebuilding.Lifting

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

variable {X Y : b.SubU i} {Z : b.SubU k}

theorem mono (x : b.Push X) (y : b.Push Y) (h : X ≤ Y) (A : b.SubU i) :
    b.cost X A ≤ b.cost Y A := by
  unfold cost
  exact iSup_mono fun D => b.T.toMeasuredSubmoduleSystem.rel_bound_enn_real (b.part_mono D.2 x y h) _

theorem absorb (x : b.Push X) (y : b.Push Y) {D : b.T.Sub i} (d : D ∈ b.T.C i)
    (h : Y ≤ b.sect D) : b.cost (X ⊔ Y) (b.sect D) = b.cost X (b.sect D) := by
  have z := b.pure (X:=b.sect D) ⟨_,d,rfl⟩
  refine le_antisymm (b.bound (b.join x y) z ?_) (b.mono x (b.join x y) le_sup_left _)
  intro S s l
  let P := b.part (S ⊔ D) X
  have g := (b.T.C i).sup_mem s d
  have p : P ∈ b.T.C i := b.part_small _ _
  have e : b.sect P = (b.sect S ⊔ b.sect D) ⊓ X := by rw [b.eq g x,b.plus s d]
  have m : S ≤ P ⊔ D := by
    rw [← b.le s,b.plus p d,e]
    intro v hv
    obtain ⟨a,m,c,k,rfl⟩ := Submodule.mem_sup.mp (l hv)
    refine Submodule.mem_sup.mpr ⟨a,⟨?_,m⟩,c,h k,rfl⟩
    exact Submodule.mem_sup.mpr ⟨a+c,hv,-c,(b.sect D).neg_mem (h k),add_neg_cancel_right a c⟩
  rw [b.bounded_target s d]
  have a := b.probe x z p (e.trans_le inf_le_right)
  rw [b.bounded_target p d] at a
  exact (b.T.toMeasuredSubmoduleSystem.rel_bound_enn_real m D).trans ((b.T.toMeasuredSubmoduleSystem.rel_identity P D).trans_le a)

theorem adding (x : b.Push X) (y : b.Push Y) : b.cost (X ⊔ Y) Y = b.cost X Y := by
  obtain ⟨m,_,a,_,⟨S,s,rfl⟩,e⟩ := b.normal y
  have eq (U : b.SubU i) (u : b.Push U) :
      b.cost U Y = b.cost (U.map (b.op a)) (b.sect S) :=
    e ▸ (b.test_cost a u s).symm
  rw [eq _ (b.join x y),eq _ x,Submodule.map_sup]
  exact b.absorb (b.forward a x) (b.forward a y) s (Submodule.map_le_iff_le_comap.mpr e.ge)

theorem balance (t : Matrix k i ℤ) (x : b.Push X) (z : b.Push Z) :
    b.cost (X.map (b.op t) ⊔ Z) Z = b.cost X (Z.comap (b.op t)) := by
  rw [b.adding (b.forward t x) z]
  obtain ⟨m,_,a,_,⟨S,s,rfl⟩,rfl⟩ := b.normal z
  rw [← b.test_cost a (b.forward t x) s]
  have e := b.test_cost (a * t) x s
  simpa only [op,arithmetic_action_identity_measured_systems,Submodule.map_comp,Submodule.comap_comp] using e

def measured : MeasuredSubmoduleSystem.{0} ℤ where
  toSubmoduleSystem := b.linear
  rel X Y := b.cost X.val Y.val
  rel_eq_zero_of_le := by intro i _ X Y h; exact b.vanish (b.form X) (b.form Y) h
  rel_inf X Y := b.restrict (b.form X) (b.form Y)
  rel_add := by intro i _ X Y Z e f; exact b.chain (b.form X) (b.form Y) (b.form Z) e f
  rel_map t X Y := b.balance t (b.form X) (b.form Y)

end Base

end CoveredGeometry
