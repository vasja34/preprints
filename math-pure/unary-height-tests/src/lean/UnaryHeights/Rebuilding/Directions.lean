module

public import UnaryHeights.Rebuilding.Escape

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

variable {X Y : b.SubU i}

theorem small_proj (a : Matrix k i ℤ) (x : b.Push X) {D : b.SubU k}
    (d : b.Small D) (h : b.cost X (D.comap (b.op a)) ≠ ∞) : b.Small (X.map (b.op a)) := by
  obtain ⟨S,s,rfl⟩ := d
  exact b.finite_small (b.forward a x) ⟨_,s,rfl⟩ (by rw [b.test_cost a x s]; exact h)

theorem direction (x : b.Push X) (y : b.Push Y) (h : b.cost X Y ≠ ∞)
    (a : Matrix i k ℤ) (e : (b.op a).range ≤ X) : (b.op a).range ≤ Y := by
  obtain ⟨m,_,t,D,d,rfl⟩ := b.normal y
  have s := b.small_proj t x d h
  have l : (b.op (t * a)).range ≤ X.map (b.op t) := by
    rw [op,arithmetic_action_identity_measured_systems,LinearMap.range_comp]
    exact Submodule.map_mono e
  have f : b.cost (X.map (b.op t)) (X.map (b.op t)) ≠ ∞ := by
    rw [b.vanish (b.forward t x) (b.forward t x) le_rfl]
    exact ENNReal.zero_ne_top
  have z := b.no_escape (b.forward t x) s f _ l
  rintro _ ⟨u,rfl⟩
  rw [Submodule.mem_comap,op,op,arithmetic_action_identity_comm,z,arithmetic_action_eq_zero]
  exact D.zero_mem

structure View (t : Matrix k i ℤ) (X : b.SubU i) : Prop where
  image : b.Small (X.map (b.op t))
  full : (b.op t).ker ≤ X

theorem common (a : Matrix k i ℤ) (x : b.Push X) {D : b.SubU k}
    (d : b.Small D) (h : b.cost X (D.comap (b.op a)) ≠ ∞)
    (g : b.cost (D.comap (b.op a)) X ≠ ∞) : b.View a X := by
  refine ⟨b.small_proj a x d h,?_⟩
  obtain ⟨t,e⟩ := b.free_kernel a
  rw [e]
  apply b.direction (b.backward a (b.pure d)) x g
  rw [← e]
  intro u hu
  rw [Submodule.mem_comap,LinearMap.mem_ker.mp hu]
  exact D.zero_mem

def project (a : Matrix k i ℤ) (X : b.SubU i) : b.T.Sub k := b.read (X.map (b.op a))

theorem project_mem (a : Matrix k i ℤ) (X : b.SubU i) : b.project a X ∈ b.T.C k :=
  b.read_small _

theorem show_project {a : Matrix k i ℤ} (x : b.View a X) :
    b.sect (b.project a X) = X.map (b.op a) := b.read_ok x.image

theorem show_back {a : Matrix k i ℤ} (x : b.View a X) :
    (b.sect (b.project a X)).comap (b.op a) = X := by
  rw [b.show_project x,Submodule.comap_map_eq,sup_eq_left.mpr x.full]

theorem oriented {a : Matrix k i ℤ} (x : b.Push X) (h : b.View a X) (g : b.View a Y) :
    b.cost X Y = b.T.rel (b.project a X) (b.project a Y) := by
  have e := b.old_cost (b.read_small (X.map (b.op a))) (b.read_small (Y.map (b.op a)))
  change b.cost (b.sect (b.project a X)) (b.sect (b.project a Y)) = _ at e
  rw [b.show_project h,b.test_cost a x (b.project_mem a Y),b.show_back g] at e
  exact e

theorem ordered {a : Matrix k i ℤ} (x : b.View a X) (y : b.View a Y) :
    b.project a X ≤ b.project a Y ↔ X ≤ Y := by
  rw [← b.le (b.project_mem a X)]
  constructor
  · intro e
    exact (b.show_back x).symm.trans_le ((Submodule.comap_mono e).trans_eq (b.show_back y))
  · intro l
    rw [b.show_project x,b.show_project y]
    exact Submodule.map_mono l

end Base

end CoveredGeometry
