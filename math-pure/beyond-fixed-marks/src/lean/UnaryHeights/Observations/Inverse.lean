module

public import UnaryHeights.Observations.Flags

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

namespace Inverse
variable {M N : SubmoduleSystem.{0} ℤ} (f : M.Hom N)
variable (b : ∀ j [Fintype j], Function.Bijective (f.app j))

def back (b : ∀ j [Fintype j], Function.Bijective (f.app j)) (X : N.Sub i) : M.Sub i :=
  (Equiv.ofBijective (f.app i) (b i)).symm X

theorem undo (x : N.Sub i) : f.app i (back f b x) = x :=
  (Equiv.ofBijective (f.app i) (b i)).apply_symm_apply x

def hom (b : ∀ j [Fintype j], Function.Bijective (f.app j)) : N.Hom M where
  app j _ := {
    toFun := back f b
    map_sup' := by
      intro X Y
      apply (b j).1
      rw [Hom.app_sup,undo,undo,undo]
    map_inf' := by
      intro X Y
      apply (b j).1
      rw [Hom.app_identity,undo,undo,undo]
    map_top' := (b j).1 ((undo f b ⊤).trans f.app_eq_top.symm)
    map_bot' := (b j).1 ((undo f b ⊥).trans f.app_eq_bot.symm) }
  app_map := by
    intro j k _ _ t X
    apply (b k).1
    change f.app k (back f b (X.map t)) = f.app k ((back f b X).map t)
    rw [f.app_map,undo,undo]
  app_comap := by
    intro j k _ _ t Y
    apply (b j).1
    change f.app j (back f b (Y.comap t)) = f.app j ((back f b Y).comap t)
    rw [f.app_comap,undo,undo]

theorem right (X : N.Sub i) : f.app i ((hom f b).app i X) = X := undo f b X
theorem left (X : M.Sub i) : (hom f b).app i (f.app i X) = X := (b i).1 (right f b _)
theorem bijective (j : Type) [Fintype j] : Function.Bijective ((hom f b).app j) :=
  ⟨Function.LeftInverse.injective (right f b),Function.RightInverse.surjective (left f b)⟩
end Inverse

end HeightTest
