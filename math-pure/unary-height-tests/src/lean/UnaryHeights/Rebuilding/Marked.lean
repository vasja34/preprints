module

public import UnaryHeights.Rebuilding.Universal

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

open RankComparison MinimalSystems
def Divisible (B : ArithmeticGaussianGeometry) : Prop := ∀ p, Divided (place B p).toSubmoduleSystem
structure Data (A B : ArithmeticGaussianGeometry) where
  z : RankComparison.Family A B
  globalLaw : Global A B z
  j : ∀ p, LocalFrame A B p
  respects : ∀ p, Preserves A B p (j p)
  point : ∀ p i [Fintype i] (S : A.M.Sub i),
    (j p).j (A.realize p S) = B.realize p (z.1.app i S)
  lat : ∀ p i [Fintype i], ∀ X ∈ (place A p).L i, (j p).j X ∈ (place B p).L i

namespace Data
variable {A B C : ArithmeticGaussianGeometry} (d : Data A B)

def Full : Prop :=
  ∀ p i [Fintype i], ∀ Y ∈ (place B p).C i, ∃ X ∈ (place A p).C i, (d.j p).j X = Y

def inclusion (A : ArithmeticGaussianGeometry) : Data A (rebuild A) where
  z := (Hom.idImpl _,fun _ => Hom.idImpl _)
  globalLaw := ⟨⟨⟨fun _ => rfl,fun _ _ => ⟨OrderIso.refl _,fun _ => rfl⟩⟩,
    fun _ => ⟨fun _ _ => ⟨OrderIso.refl _,fun _ => rfl⟩,fun _ _ _ => rfl⟩⟩,
    fun _ _ _ _ => rfl⟩
  j p := (base A p).frame
  respects p := ⟨fun x => (base A p).frame.mem_c x,rfl,
    fun s {_} _ {_} x => ((base A p).frame.scale_j s x).symm,
    fun g {_} _ {_} x => ((base A p).frame.move_j (A.localAct p) g x).symm⟩
  point _ _ _ _ := rfl
  lat p _ _ _ x := (base A p).frame.mem_l x

theorem inclusion_full (A : ArithmeticGaussianGeometry) : (inclusion A).Full := fun _ _ _ _ h => h

def self (A : ArithmeticGaussianGeometry) : Data A A where
  z := (Hom.idImpl _,fun _ => Hom.idImpl _)
  globalLaw := (inclusion A).globalLaw
  j _ := ⟨id,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ => rfl⟩
  respects _ := ⟨fun x => x,rfl,fun _ {_} _ {_} _ => rfl,fun _ {_} _ {_} _ => rfl⟩
  point _ _ _ _ := rfl
  lat _ _ _ _ x := x

def lift (p : Nat.Primes) : LocalFrame A (rebuild B) p where
  j X := ((inclusion B).j p).j ((d.j p).j X)
  zero := by intro i _;rw [(d.j p).zero,((inclusion B).j p).zero]
  add x y := by rw [(d.j p).add x y,((inclusion B).j p).add ((d.respects p).into x) ((d.respects p).into y)]
  image t _ x := by rw [(d.j p).image t x,((inclusion B).j p).image t ((d.respects p).into x)]
  pull t _ _ x y := by rw [(d.j p).pull t x y,((inclusion B).j p).pull t ((d.respects p).into x) ((d.respects p).into y)]
  rel x y := by rw [((inclusion B).j p).rel ((d.respects p).into x) ((d.respects p).into y),(d.j p).rel x y]

def lifted : Data A (rebuild B) where
  z := d.z
  globalLaw := d.globalLaw
  j := d.lift
  respects p := by
    have c := d.respects p
    have e := (inclusion B).respects p
    refine ⟨fun x => e.into (c.into x),?_,?_,?_⟩
    · exact (congrArg ((inclusion B).j p).j c.unit).trans e.unit
    · intro s i _ X x
      exact (congrArg ((inclusion B).j p).j (c.scale s x)).trans (e.scale s (c.into x))
    · intro g i _ X x
      exact (congrArg ((inclusion B).j p).j (c.action g x)).trans (e.action g (c.into x))
  point p i _ S := congrArg ((inclusion B).j p).j (d.point p i S)
  lat p i _ X x := (inclusion B).lat p i _ (d.lat p i X x)

theorem lifted_full (u : d.Full) : d.lifted.Full := by
  intro p i _ Y y
  obtain ⟨V,v,rfl⟩ := inclusion_full B p i Y y
  obtain ⟨X,x,rfl⟩ := u p i V v
  exact ⟨_,x,rfl⟩
end Data

end CoveredGeometry
