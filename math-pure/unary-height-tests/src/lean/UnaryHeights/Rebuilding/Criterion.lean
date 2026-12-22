module

public import UnaryHeights.Rebuilding.Assembly

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
open RankComparison MinimalSystems
namespace Data
variable {A B : ArithmeticGaussianGeometry} (d : Data A B) (h : Divisible B)

variable {u : Triple (rebuild A) B} (e : Embeds (rebuild A) B u)
def recoverAt (e : Embeds (rebuild A) B u) (p : Nat.Primes) : LocalFrame A B p where
  j X := (u.2 p).app _ (((inclusion A).j p).j X)
  zero := by intro i _;rw [((inclusion A).j p).zero,Hom.app_eq_bot]
  add x y := by rw [((inclusion A).j p).add x y,Hom.app_sup]
  image t _ x := by rw [((inclusion A).j p).image t x,Hom.app_map]
  pull t _ _ x y := by rw [((inclusion A).j p).pull t x y,Hom.app_identity,Hom.app_comap]
  rel x y := by rw [(e.2 p).2.1,((inclusion A).j p).rel x y]

def recover (e : Embeds (rebuild A) B u) : Data A B where
  z := u.1
  globalLaw := ⟨e.1.1,fun p => (e.2 p).1⟩
  j := recoverAt e
  respects p := by
    have a := (inclusion A).respects p
    have c := (e.1.2 p).1
    refine ⟨fun x => c.maps _ (a.into x),?_,?_,?_⟩
    · exact (congrArg ((u.2 p).app Unit) a.unit).trans c.unit
    · intro s i _ X x
      exact (congrArg ((u.2 p).app i) (a.scale s x)).trans (c.scale s _ (a.into x))
    · intro g i _ X x
      exact (congrArg ((u.2 p).app i) (a.action g x)).trans (c.moves g _ (a.into x))
  point p i _ S := (e.1.2 p).2 i S
  lat p i _ X x := (e.2 p).2.2 i _ ((inclusion A).lat p i X x)

theorem necessary (_e : Embeds (rebuild A) B u) : Divisible B :=
  fun p => Divided.along (M:=(place (rebuild A) p).toSubmoduleSystem) (own (base A p)) (u.2 p)

end Data
variable {A B : ArithmeticGaussianGeometry}

theorem criterion (m : Minimal A) :
    (∃! u, Embeds (rebuild A) B u) ↔ Nonempty (Data A B) ∧ Divisible B := by
  constructor
  · rintro ⟨u,e,-⟩
    exact ⟨⟨Data.recover e⟩,Data.necessary e⟩
  · rintro ⟨⟨d⟩,h⟩
    exact unique_embedding (minimal A m) (d.embed h)

def EquivalentAt (A B : ArithmeticGaussianGeometry) (u : Triple A B) : Prop :=
  Embeds A B u ∧ ∀ p i [Fintype i], Function.Bijective ((u.2 p).app i)

theorem equivalence (m : Minimal A) (n : Minimal B) (d : Data A B) (f : d.Full)
    (h : Divisible B) : ∃! u, EquivalentAt (rebuild A) B u :=
  ⟨_,⟨d.embed h,d.bijective h n f⟩,fun _ v => rigid (minimal A m) v.1.1 (d.embed h).1⟩

theorem own_iff (m : Minimal A) :
    (∃! u, EquivalentAt (rebuild A) A u) ↔ Divisible A := by
  constructor
  · rintro ⟨u,e,-⟩
    exact Data.necessary e.1
  · exact equivalence m m (Data.self A) (fun _ _ _ X x => ⟨X,x,rfl⟩)

theorem idempotent (m : Minimal A) :
    ∃! u, EquivalentAt (rebuild (rebuild A)) (rebuild A) u :=
  (own_iff (minimal A m)).mpr (scalars (all_points A))

end CoveredGeometry
