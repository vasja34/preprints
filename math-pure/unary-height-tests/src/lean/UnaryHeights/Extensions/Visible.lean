module

public import UnaryHeights.Extensions.Core

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Modify
open MarkedSystem MinimalSystems
variable (A : ArithmeticGaussianGeometry) (w : Atlas A) (p : Nat.Primes) {i k : Type} [Fintype i] [Fintype k]

variable (m : Minimal A)
def visible (h : Minimal A) : Frame (place A p) (place (reduced A w) p).toCompleteMeasuredSubmoduleSystem where
  j X := down A w p X
  zero := by
    intro j _
    apply up_injective A w p
    rw [round A w p h ((place A p).bot_mem' _),(F A w p).zero]
    exact (Hom.app_eq_bot (inclusion (raw A w) p)).symm
  add := by
    intro j _ X Y x y
    apply up_injective A w p
    rw [round A w p h (((place A p).C _).sup_mem x y),(F A w p).add x y]
    exact (congrArg₂ (· ⊔ ·) (round A w p h x).symm (round A w p h y).symm).trans
      (Hom.app_sup (inclusion (raw A w) p) _ _).symm
  image := by
    intro j l _ _ t X x
    apply up_injective A w p
    rw [round A w p h ((place A p).map_mem_C _ _ x),(F A w p).image t x,← round A w p h x]
    exact (Hom.app_map (inclusion (raw A w) p) _ _).symm
  pull := by
    intro j l _ _ t X Y x y
    apply up_injective A w p
    rw [round A w p h ((place A p).inf_comap_mem_C t _ x _ y),(F A w p).pull t x y,
      ← round A w p h x,← round A w p h y]
    rfl
  rel := by
    intro j _ X Y x y
    exact (congrArg₂ (w.N p).rel (round A w p h x) (round A w p h y)).trans ((F A w p).rel x y)

include m
theorem levels (j : Type) [Fintype j] :
    Nonempty ((place A p).C j ≃o (place (reduced A w) p).C j) ∧
    Nonempty ((place A p).L j ≃o (place (reduced A w) p).L j) := by
  let b := visible A w p m
  have e : b.C j = (place (reduced A w) p).C j := by
    apply SetLike.ext
    intro Y
    exact (exact_c A w p m Y).symm
  have l : b.L j = (place (reduced A w) p).L j := by
    apply SetLike.ext
    intro Y
    exact (exact_l A w p m Y).symm
  rw [← e,← l]
  exact ⟨⟨b.cl j⟩,⟨b.lat j⟩⟩

theorem marked (S : A.M.Sub i) :
    down A w p (A.realize p S) = (reduced A w).realize p S :=
  up_injective A w p (round A w p m (cl A p S))

theorem send_c {X : (place A p).Sub i} (x : X ∈ (place A p).C i) :
    down A w p X ∈ (place (reduced A w) p).C i := (exact_c A w p m _).mpr ⟨_,x,rfl⟩

theorem scales (s : ℝ) {X : (place A p).Sub i} (x : X ∈ (place A p).C i) :
    down A w p ((place A p).scale s X) = (place (reduced A w) p).scale s (down A w p X) := by
  apply up_injective A w p
  rw [round A w p m ((place A p).scale_mem_C _ _ x)]
  refine ((F A w p).scale_j s x).symm.trans ?_
  rw [← round A w p m x]
  exact ((include_laws (raw A w) p).scale s _ (send_c A w p m x)).symm

theorem moves (g : renamingGroup MixedAlphabetIndex) {X : (place A p).Sub i} (x : X ∈ (place A p).C i) :
    down A w p ((A.localAct p).app g X) = ((reduced A w).localAct p).app g (down A w p X) := by
  apply up_injective A w p
  rw [round A w p m ((A.localAct p).mem _ _ x)]
  refine ((F A w p).move_j (A.localAct p) g x).symm.trans ?_
  rw [← round A w p m x]
  exact ((include_laws (raw A w) p).moves g _ (send_c A w p m x)).symm

end Modify
end LocalExtensions
