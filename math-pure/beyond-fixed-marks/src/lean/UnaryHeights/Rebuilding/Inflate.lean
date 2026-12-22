module

public import UnaryHeights.Rebuilding.Transport

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

namespace Copies
variable (b : Base) (I : Type) [Nonempty I]
def frame : Frame b.T (complete b.space I) where
  j X := (hom b.space I).app _ (b.frame.j X)
  zero := by intro i _;rw [b.frame.zero,Hom.app_eq_bot];rfl
  add x y := by rw [b.frame.add x y,Hom.app_sup];rfl
  image t _ x := by rw [b.frame.image t x,Hom.app_map];rfl
  pull t _ _ x y := by rw [b.frame.pull t x y,Hom.app_identity,Hom.app_comap];rfl
  rel x y := by rw [same,b.frame.rel x y]

omit [Nonempty I] in
theorem finite_cover (x : Unit → V b.space I) (s : Finset I) :
    ∃ D ∈ b.T.C Unit, ∀ u ∈ s, col b.space I x u ∈ (b.frame.j D).val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,b.T.bot_mem' _,by simp⟩
  | insert u s _ ih =>
    obtain ⟨D,d,m⟩ := ih
    obtain ⟨E,e,v⟩ := b.covers (col b.space I x u)
    refine ⟨_,(b.T.C Unit).sup_mem d e,fun w h => ?_⟩
    rw [b.frame.add d e]
    rcases Finset.mem_insert.mp h with rfl|hw
    · exact (show b.frame.j E ≤ b.frame.j D ⊔ b.frame.j E from le_sup_right) (by rw [b.val e];exact v)
    · exact (show b.frame.j D ≤ b.frame.j D ⊔ b.frame.j E from le_sup_left) (m _ hw)

theorem covered (x : Unit → V b.space I) :
    ∃ D ∈ b.T.C Unit, x ∈ ((frame b I).j D).val := by
  obtain ⟨D,d,m⟩ := finite_cover b I x (x ()).support
  refine ⟨D,d,?_⟩
  change ∀ u, col b.space I x u ∈ (b.frame.j D).val
  intro u
  by_cases h : u ∈ (x ()).support
  · exact m u h
  · have z : col b.space I x u = 0 := funext fun j => by
      cases j
      exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h)
    rw [z]
    exact Submodule.zero_mem _

open MinimalSystems
variable (A : ArithmeticGaussianGeometry) (X : Nat.Primes → Type)
def layers : Atlas A where
  N p := complete (base A p).space (Set (X p))
  f p := frame (base A p) _

def large := Modify.reduced A (layers A X)

theorem all (m : Minimal A) : Exhaustive (large A X) := by
  intro p x
  obtain ⟨D,d,r⟩ := covered (base A p) (Set (X p)) x
  refine ⟨_,Modify.send_c A (layers A X) p m d,?_⟩
  change x ∈ (Modify.up A (layers A X) p (Modify.down A (layers A X) p D)).val
  rw [Modify.round A (layers A X) p m d]
  exact r

theorem bigger (p : Nat.Primes) :
    ∀ g : (place (large A X) p).W → X p, ¬ Function.Injective g := by
  classical
  have : Nontrivial (base A p).space.W := (LocalExtensions.internal A p).1
  obtain ⟨v,hv⟩ := exists_ne (0 : (base A p).space.W)
  let f (s : Set (X p)) : (place (large A X) p).W := Finsupp.single s v
  have inj : Function.Injective f := by
    intro s t e
    by_contra ne
    have z := congrArg (fun y : Set (X p) →₀ (base A p).space.W => y t) e
    change (Finsupp.single s v) t = (Finsupp.single t v) t at z
    rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne (Ne.symm ne)] at z
    exact hv z.symm
  exact fun g h => Function.cantor_injective (g ∘ f) (h.comp inj)
end Copies

end CoveredGeometry
