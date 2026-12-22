module

public import UnaryHeights.Rebuilding.Operations

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]
variable {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame b.T N) (h : Divided N.toSubmoduleSystem)

def Agrees (g : Hom b.space.toSubmoduleSystem N.toSubmoduleSystem) : Prop :=
  ∀ i [Fintype i] (S : b.T.Sub i), S ∈ b.T.C i → g.app i (b.frame.j S) = f.j S

def Exact (g : Hom b.space.toSubmoduleSystem N.toSubmoduleSystem) : Prop :=
  b.Agrees f g ∧ ∀ i [Fintype i] (X Y : b.space.Sub i),
    N.rel (g.app i X) (g.app i Y) = b.space.rel X Y

theorem uniqueness {g k : Hom b.space.toSubmoduleSystem N.toSubmoduleSystem}
    (u : b.Agrees f g) (v : b.Agrees f k) : g = k := by
  apply Hom.ext
  intro i _ X
  obtain ⟨_,_,a,S,s,rfl⟩ := b.one_step X
  rw [g.app_comap,k.app_comap,u _ _ s,v _ _ s]

theorem unique_extension (h : Divided N.toSubmoduleSystem) : b.Exact f (b.extension f h) :=
  ⟨fun _ _ _ s => b.on_mark f h s,fun _ _ => b.isometry f h⟩

theorem universal : (∃! g, b.Exact f g) ↔ Divided N.toSubmoduleSystem :=
  ⟨fun e => Divided.along (M:=b.space.toSubmoduleSystem) (own b) e.exists.choose,
   fun r => ⟨_,b.unique_extension f r,fun _ u =>
     b.uniqueness f u.1 (b.unique_extension f r).1⟩⟩

theorem automatic {g : Hom b.space.toSubmoduleSystem N.toSubmoduleSystem}
    (u : b.Agrees f g) : b.Exact f g := by
  have z := b.unique_extension f (Divided.along (M:=b.space.toSubmoduleSystem) (own b) g)
  exact (b.uniqueness f u z.1).symm ▸ z

include f in
theorem enough : Nonempty (Hom b.space.toSubmoduleSystem N.toSubmoduleSystem) ↔ Divided N.toSubmoduleSystem := by
  -- The frame supplies the values on the marked submodules.
  constructor
  · rintro ⟨g⟩
    exact Divided.along (M:=b.space.toSubmoduleSystem) (own b) g
  · exact fun r => ⟨b.extension f r⟩

end Base

open MarkedSystem
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℤ} {T : ArithmeticProofFramework.ClosedSubmoduleSystem}

def imageFamily (g : Hom M.toSubmoduleSystem T.toSubmoduleSystem)
    (e : ∀ i [Fintype i] X Y, T.rel (g.app i X) (g.app i Y) = M.rel X Y)
    (r : ∀ i [Fintype i], ∀ S ∈ T.C i, S ∈ Set.range (g.app i)) :
    Domain.Family T where
  parts i _ := Set.range (g.app i)
  linear := by
    constructor
    · exact fun i _ => ⟨_,g.app_eq_bot⟩
    · rintro _ _ _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
      exact ⟨_,g.app_identity X Y⟩
    · rintro _ _ _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
      exact ⟨_,g.app_sup X Y⟩
    · rintro _ _ _ _ a _ ⟨X,rfl⟩
      exact ⟨_,g.app_map a X⟩
    · rintro _ _ _ _ a _ ⟨X,rfl⟩
      exact ⟨_,g.app_comap a X⟩
  contains i _ _ s := r i _ s
  closed i _ := Domain.complete_image (M:=M) (N:=T.toCompleteMeasuredSubmoduleSystem) _ (e i)

theorem onto {A : ArithmeticGaussianGeometry} {p : Nat.Primes} (m : Domain.NoSmaller A p)
    (g : Hom M.toSubmoduleSystem (place A p).toSubmoduleSystem)
    (e : ∀ i [Fintype i] X Y, (place A p).rel (g.app i X) (g.app i Y) = M.rel X Y)
    (r : ∀ i [Fintype i], ∀ S ∈ (place A p).C i, S ∈ Set.range (g.app i))
    (i : Type) [Fintype i] : Function.Bijective (g.app i) := by
  constructor
  · intro X Y h
    exact le_antisymm (M.strict (by rw [← e i,h];exact (place A p).rel_eq_zero_of_le le_rfl))
      (M.strict (by rw [← e i,h];exact (place A p).rel_eq_zero_of_le le_rfl))
  · have full : Set.range (g.app i) = Set.univ :=
      m.2 (imageFamily (M:=M) (T:=place A p) g e r) i
    exact Set.range_eq_univ.mp full

end CoveredGeometry
