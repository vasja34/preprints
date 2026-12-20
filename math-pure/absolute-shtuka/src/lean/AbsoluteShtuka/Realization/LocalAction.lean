module

public import AbsoluteShtuka.Realization.LocalLattice

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization.Domain
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
set_option maxHeartbeats 1400000
variable {T : ClosedSubmoduleSystem} {Γ : Type} [Group Γ] (a : T.Action Γ) {i k : Type} [Fintype i] [Fintype k]

def move (g : Γ) (X : (core T).Sub i) := back T (a.app g (up T X))

theorem moves (g : Γ) {X : (core T).Sub i} (h : X ∈ cls T i) :
    up T (move a g X) = a.app g (up T X) := up_back T (a.mem g _ h)

theorem stays (g : Γ) {X : (core T).Sub i} (h : X ∈ cls T i) : move a g X ∈ cls T i :=
  show up T (move a g X) ∈ T.C i from (moves a g h).symm ▸ a.mem g _ h

theorem up_map (T : ClosedSubmoduleSystem) (t : Matrix k i ℤ) (X : (core T).Sub i) :
    up T (X.map t) = (up T X).map t := rfl

theorem up_pull (T : ClosedSubmoduleSystem) (t : Matrix k i ℤ) (X : (core T).Sub i) (Y : (core T).Sub k) :
    up T (X ⊓ Y.comap t) = up T X ⊓ (up T Y).comap t := rfl

theorem up_direct (T : ClosedSubmoduleSystem) (X : (core T).Sub i) (Y : (core T).Sub k) :
    up T (X.directSum Y) = (up T X).directSum (up T Y) := rfl

def motion : (model T).Action Γ where
  app g _ _ := move a g
  mem g _ _ _ h := stays a g h
  one X h := inject T ((moves a 1 h).trans (a.one _ h))
  mul g b _ _ X h := by
    apply inject T
    erw [moves a _ h,moves a _ (stays a b h),moves a _ h]
    exact a.mul _ _ _ h
  rel := by
    intro g j _ X h Y k
    change T.rel (up T (move a g X)) (up T (move a g Y)) = _
    rw [moves a _ h,moves a _ k]
    exact a.rel _ _ h _ k
  o g j _ := inject T ((moves a g ((model T).L_le_C j ((model T).pow_mem j))).trans (a.o g j))
  sup := by
    intro g j _ X h Y k
    apply inject T
    erw [moves a _ (((model T).C j).sup_mem h k),up_sup,up_sup,moves a _ h,moves a _ k]
    exact a.sup _ _ h _ k
  map := by
    intro g j l _ _ t X h
    apply inject T
    erw [moves a _ ((model T).map_mem_C t X h),up_map,up_map,moves a _ h]
    exact a.map _ _ _ h
  inf_comap := by
    intro g j l _ _ t X h Y k
    apply inject T
    erw [moves a _ ((model T).inf_comap_mem_C t X h Y k),up_pull,up_pull,moves a _ h,moves a _ k]
    exact a.inf_comap _ _ _ h _ k
  directSum := by
    intro g j l _ _ X h Y k
    apply inject T
    erw [moves a _ ((model T).directSum_mem_C X h Y k),up_direct,up_direct,moves a _ h,moves a _ k]
    exact a.directSum _ _ h _ k
  scale := by
    intro g t j _ X h
    apply inject T
    erw [moves a _ ((model T).scale_mem_C t X h),scale_up T _ X h,
      scale_up T _ _ (stays a g h),moves a _ h]
    exact a.scale _ _ _ h

#print axioms motion
end AbsoluteShtuka.Realization.Domain
