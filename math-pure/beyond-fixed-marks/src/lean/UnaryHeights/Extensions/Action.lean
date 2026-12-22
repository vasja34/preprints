module

public import UnaryHeights.Extensions.Model

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Frame
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame T N)
  {i k : Type} [Fintype i] [Fintype k] {X Y : T.Sub i} {Z : T.Sub k}

variable {G : Type} [Group G] (a : T.Action G)

def move (g : G) (U : N.Sub i) := f.j (a.app g (f.read U))

theorem move_j (g : G) (x : X ∈ T.C i) : f.move a g (f.j X) = f.j (a.app g X) := by
  rw [move,f.read_eq x]

def action : f.model.Action G where
  app g _ _ := f.move a g
  mem := by
    rintro g i _ _ ⟨X,x,rfl⟩
    exact ⟨_,a.mem _ _ x,(f.move_j a g x).symm⟩
  one := by
    rintro i _ _ ⟨X,x,rfl⟩
    rw [f.move_j a 1 x,a.one X x]
  mul := by
    rintro g h i _ _ ⟨X,x,rfl⟩
    rw [f.move_j a _ x,f.move_j a _ x,f.move_j a _ (a.mem _ _ x),a.mul _ _ _ x]
  rel := by
    rintro g i _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    change N.rel _ _ = N.rel (f.j X) (f.j Y)
    rw [f.move_j a g x,f.move_j a g y,f.rel (a.mem _ _ x) (a.mem _ _ y),f.rel x y,a.rel _ _ x _ y]
  o := by
    intro g i _
    change f.move a g ((f.j T.o).pow i) = (f.j T.o).pow i
    rw [← f.origin,f.move_j a g h_ss_identity_mem,a.o]
  sup := by
    rintro g i _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    erw [← f.add x y,f.move_j a _ ((T.C i).sup_mem x y),a.sup _ _ x _ y,
      f.add (a.mem _ _ x) (a.mem _ _ y),f.move_j a g x,f.move_j a g y]
    rfl
  map := by
    rintro g i k _ _ t _ ⟨X,x,rfl⟩
    erw [← f.image t x,f.move_j a _ (T.map_mem_C _ _ x),a.map _ _ _ x,
      f.image _ (a.mem _ _ x),f.move_j a g x]
    rfl
  inf_comap := by
    rintro g i k _ _ t _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    erw [← f.pull t x y,f.move_j a g (T.inf_comap_mem_C _ _ x _ y),a.inf_comap _ _ _ x _ y,
      f.pull _ (a.mem _ _ x) (a.mem _ _ y),f.move_j a g x,f.move_j a g y]
    rfl
  directSum := by
    rintro g i k _ _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    erw [← f.direct x y,f.move_j a g (T.directSum_mem_C _ x _ y),a.directSum _ _ x _ y,
      f.direct (a.mem _ _ x) (a.mem _ _ y),f.move_j a g x,f.move_j a g y]
    rfl
  scale := by
    rintro g t i _ _ ⟨X,x,rfl⟩
    change f.move a g (f.scale t (f.j X)) = f.scale t (f.move a g (f.j X))
    rw [f.scale_j _ x,f.move_j a _ (T.scale_mem_C _ _ x),a.scale _ _ _ x,
      f.move_j a g x,f.scale_j _ (a.mem _ _ x)]

end Frame
end LocalExtensions
