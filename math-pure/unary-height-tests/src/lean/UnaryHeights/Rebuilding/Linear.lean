module

public import UnaryHeights.Rebuilding.Forms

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

omit [Fintype i] in
theorem joint (a : Matrix i k ℤ) (c : Matrix i m ℤ) :
    (b.op (Matrix.fromCols a c)).range = (b.op a).range ⊔ (b.op c).range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,(arithmetic_action_from_cols a c x).symm⟩
  · intro h
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨Sum.elim u v,arithmetic_action_from_cols _ _ _⟩

theorem join (x : b.Push X) (y : b.Push Y) : b.Push (X ⊔ Y) := by
  obtain ⟨k,_,a,S,s,rfl⟩ := x
  obtain ⟨m,_,c,R,r,rfl⟩ := y
  refine ⟨k ⊕ m,inferInstance,Matrix.fromCols a c,_,b.small_join s r,?_⟩
  rw [b.joint,sup_sup_sup_comm]

theorem inter (x : b.Push X) (y : b.Push Y) : b.Push (X ⊓ Y) := by
  obtain ⟨k,_,a,S,s,rfl⟩ := b.normal x
  obtain ⟨m,_,c,R,r,rfl⟩ := b.normal y
  refine b.solve ⟨k ⊕ m,inferInstance,Matrix.fromRows a c,_,b.product s r,?_⟩
  ext z
  rw [Submodule.mem_comap,op,arithmetic_action_eq_elim]
  exact Iff.rfl

theorem forward (a : Matrix k i ℤ) (x : b.Push X) : b.Push (X.map (b.op a)) := by
  obtain ⟨m,_,c,S,s,rfl⟩ := x
  refine ⟨m,inferInstance,a * c,_,b.small_image a s,?_⟩
  simp only [Submodule.map_sup,op,arithmetic_action_identity_measured_systems,LinearMap.range_comp]

theorem backward (a : Matrix k i ℤ) (z : b.Push Z) : b.Push (Z.comap (b.op a)) := by
  obtain ⟨m,_,c,S,s,rfl⟩ := b.normal z
  refine b.solve ⟨m,inferInstance,c * a,_,s,?_⟩
  rw [op,arithmetic_action_identity_measured_systems,Submodule.comap_comp]

def Domain (i : Type) : Set (b.SubU i) := {S | ∀ f : Fintype i, @Push b i f S}

theorem admissible : X ∈ b.Domain i ↔ b.Push X := by
  let fi : Fintype i := inferInstance
  refine ⟨fun e => e fi,fun h f => ?_⟩
  rw [Subsingleton.elim f fi]
  exact h

def linear : SubmoduleSystem.{0} ℤ where
  W := b.V
  D := b.Domain
  bot_mem i _ := b.admissible.mpr (b.pure (b.initial i))
  inf_mem u v := b.admissible.mpr (b.inter (b.admissible.mp u) (b.admissible.mp v))
  sup_mem u v := b.admissible.mpr (b.join (b.admissible.mp u) (b.admissible.mp v))
  map_mem a _ h := b.admissible.mpr (b.forward a (b.admissible.mp h))
  comap_mem a _ h := b.admissible.mpr (b.backward a (b.admissible.mp h))

def pack (X : b.SubU i) (h : b.Push X) : b.linear.Sub i := ⟨X,b.admissible.mpr h⟩

theorem form (Z : b.linear.Sub i) : b.Push Z.val := b.admissible.mp Z.property

end Base

end CoveredGeometry
