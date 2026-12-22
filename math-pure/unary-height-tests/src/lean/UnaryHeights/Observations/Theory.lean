module

public import UnaryHeights.Observations.Direct

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

def code (A : ArithmeticGaussianGeometry) : Set (Nat.Primes × Word Unit) :=
  {u | 0 < u.2.height A u.1}

theorem subset : code A ⊆ code B ↔ ∀ p, Equal A B p :=
  ⟨fun h l => lines.mp (fun x a => h (show (l,x) ∈ code A from a)),
    fun h ⟨l,x⟩ a => lines.mpr (h l) x a⟩

theorem antichain (h : code A ⊆ code B) : code A = code B :=
  Set.Subset.antisymm h (subset.mpr fun l => Equal.flip (subset.mp h l))

theorem separate : ¬ code A ⊆ code B ↔ ∃ p, Apart A B p ∧ Apart B A p := by
  rw [subset,not_forall]
  exact ⟨fun ⟨l,e⟩ => ⟨l,apart.mpr e,apart.mpr (fun h => e (Equal.flip h))⟩,
    fun ⟨l,g,_⟩ => ⟨l,apart.mp g⟩⟩

theorem from_data (d : Data A B) : code A = code B :=
  antichain (subset.mpr (necessary d))

theorem original (A : ArithmeticGaussianGeometry) : code A = code (rebuild A) := from_data (Data.inclusion A)

theorem marked_iff (m : MinimalSystems.Minimal A) (b : Entire B) :
    Nonempty (Data A B) ↔ code A ⊆ code B :=
  ⟨fun ⟨d⟩ => (from_data d).le,fun h => ⟨assemble m b (subset.mp h)⟩⟩

def restrict {u : Triple A B} (h : Embeds A B u) : Data A B where
  z := u.1
  globalLaw := ⟨h.1.1,fun l => (h.2 l).1⟩
  j l := {
    j := (u.2 l).app _
    zero _ _ := Hom.app_eq_bot _
    add _ _ := Hom.app_sup _ _ _
    image t _ _ := Hom.app_map _ t _
    pull t _ _ _ _ := by rw [Hom.app_identity,Hom.app_comap]
    rel _ _ := (h.2 l).2.1 _ _ _ }
  respects l :=
    let v := (h.1.2 l).1
    ⟨fun x => v.maps _ x,v.unit,fun s {_} _ {_} x => v.scale s _ x,
      fun g {_} _ {_} x => v.moves g _ x⟩
  point l := (h.1.2 l).2
  lat l := (h.2 l).2.2

theorem direct (m : MinimalSystems.Minimal A) (n : MinimalSystems.Minimal B) (a : CoveredGeometry.Divisible A) :
    (∃! u, EquivalentAt A B u) ↔ code A ⊆ code B ∧ Balanced B := by
  constructor
  · rintro ⟨u,⟨h,_⟩,-⟩
    exact ⟨(from_data (restrict h)).le,(balance B).mp fun l => Divided.along (a l) (u.2 l)⟩
  · rintro ⟨h,r⟩
    have t := Direct.full m a (assemble m n.1.2.1 (subset.mp h)) ((balance B).mpr r) n
      (onto m n (subset.mp h))
    exact ⟨_,t,fun _ v => MinimalSystems.rigid m v.1.1 t.1.1⟩

theorem upgrade (m : MinimalSystems.Minimal A) (n : MinimalSystems.Minimal B) (a : CoveredGeometry.Divisible A)
    {u : Triple A B} (h : Embeds A B u) : EquivalentAt A B u := by
  have z := (direct m n a).mpr
    ⟨(from_data (restrict h)).le,(balance B).mp fun l => Divided.along (a l) (u.2 l)⟩
  obtain ⟨v,e,-⟩ := z
  exact (MinimalSystems.rigid m e.1.1 h.1) ▸ e

end HeightTest
