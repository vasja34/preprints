module

public import AbsoluteShtuka.Profiles.WindowLimits

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles.Window
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {p : Nat.Primes} (w : Window T p) {i : Type} [Fintype i]
variable {G : Type} [Group G] (a : T.Action G)
set_option maxHeartbeats 1400000

def move (g : G) (X : w.D.toSubmoduleSystem.Sub i) := w.app (a.app g (w.back X))
theorem moves (g : G) {X : T.Sub i} (x : X ∈ T.C i) :
    w.move a g (w.app X) = w.app (a.app g X) := by rw [move,w.recover x]

def action : w.model.Action G where
  app g _ _ := w.move a g
  mem := by
    rintro g i _ _ ⟨X,x,rfl⟩
    exact ⟨_,a.mem _ _ x,(w.moves a g x).symm⟩
  one := by
    rintro i _ _ ⟨X,x,rfl⟩
    rw [w.moves a _ x,a.one _ x]
  mul := by
    rintro g b i _ _ ⟨X,x,rfl⟩
    rw [w.moves a _ x,w.moves a _ x,w.moves a _ (a.mem _ _ x),a.mul _ _ _ x]
  rel := by
    rintro g i _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    change w.D.rel (w.move a g (w.app X)) (w.move a g (w.app Y)) = w.D.rel (w.app X) (w.app Y)
    rw [w.moves a _ x,w.moves a _ y,w.index (a.mem _ _ x) (a.mem _ _ y),w.index x y,a.rel _ _ x _ y]
  o := by
    intro g i _
    change w.move a g ((w.app T.o).pow i) = (w.app T.o).pow i
    rw [← w.unit,w.moves a _ h_ss_identity_mem,a.o]
  sup := by
    rintro g i _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    erw [← w.join x y,w.moves a _ ((T.C i).sup_mem x y),a.sup _ _ x _ y,
      w.join (a.mem _ _ x) (a.mem _ _ y),w.moves a _ x,w.moves a _ y]
    rfl
  map := by
    rintro g i j _ _ t _ ⟨X,x,rfl⟩
    erw [← w.image t x,w.moves a _ (T.map_mem_C _ _ x),a.map _ _ _ x,w.image _ (a.mem _ _ x),w.moves a _ x]
    rfl
  inf_comap := by
    rintro g i j _ _ t _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    erw [← w.pull t x y,w.moves a _ (T.inf_comap_mem_C _ _ x _ y),a.inf_comap _ _ _ x _ y,
      w.pull _ (a.mem _ _ x) (a.mem _ _ y),w.moves a _ x,w.moves a _ y]
    rfl
  directSum := by
    rintro g i j _ _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    erw [← w.direct x y,w.moves a _ (T.directSum_mem_C _ x _ y),a.directSum _ _ x _ y,
      w.direct (a.mem _ _ x) (a.mem _ _ y),w.moves a _ x,w.moves a _ y]
    rfl
  scale := by
    rintro g s i _ _ ⟨X,x,rfl⟩
    change w.move a g (w.scale s (w.app X)) = w.scale s (w.move a g (w.app X))
    rw [w.at_scale _ x,w.moves a _ (T.scale_mem_C _ _ x),a.scale _ _ _ x,
      w.moves a _ x,w.at_scale _ (a.mem _ _ x)]

theorem pure {X : T.Sub i} (x : T.IsPure X) : w.model.IsPure (w.app X) := by
  refine ⟨⟨X,x.1,rfl⟩,?_,fun t h => ?_⟩
  · change w.app X ≤ (w.app T.o).pow i
    rw [← w.unit]
    exact (w.order x.1 h_ss_identity_mem).mpr x.2.1
  · change w.app X ⊓ w.scale t ((w.app T.o).pow i) = w.scale t (w.app X)
    rw [w.at_base,← w.meet x.1 (T.scale_mem_C _ _ h_ss_identity_mem),x.2.2 _ h,w.at_scale _ x.1]

theorem rank {X : T.Sub i} (x : X ∈ T.C i) : w.model.localRank (w.app X) = T.localRank X := by
  change (w.D.rel (w.app X) (w.scale 1 ((w.app T.o).pow i))).toReal = _
  rw [w.at_base,w.index x (T.scale_mem_C _ _ h_ss_identity_mem)]
  rfl

#print axioms action
#print axioms pure
#print axioms rank
end AbsoluteShtuka.Profiles.Window
