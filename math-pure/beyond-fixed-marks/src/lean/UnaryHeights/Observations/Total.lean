module

public import UnaryHeights.Observations.Points

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

def projection (e : Equal A B p) : Allowed A p where
  lat j _ := {
    carrier := {X | ∃ Y, Both A B p X Y}
    supClosed' := by
      rintro _ ⟨_,h⟩ _ ⟨_,l⟩
      exact ⟨_,h.sup l⟩
    infClosed' := by
      rintro _ ⟨_,h⟩ _ ⟨_,l⟩
      exact ⟨_,(h.pair.meet l.pair).both e (((place A p).L j).inf_mem h.lat l.lat)⟩ }
  cl _ _ := {
    carrier := {X | ∃ Y, MatchAt A B p X Y}
    supClosed' := by
      rintro _ ⟨_,h⟩ _ ⟨_,l⟩
      exact ⟨_,h.sup l⟩
    infClosed' := by
      rintro _ ⟨_,h⟩ _ ⟨_,l⟩
      exact ⟨_,h.meet l⟩ }
  small := by rintro _ _ _ ⟨_,h⟩; exact h.lat
  inside := by rintro _ _ _ ⟨_,h⟩; exact h.left
  sub := by rintro _ _ _ ⟨_,h⟩; exact ⟨_,h.pair⟩
  basic j _ := ⟨_,Both.base A B p j⟩
  inv := by
    rintro _ _ _ _ t _ ⟨_,h⟩ _ ⟨_,l⟩
    exact ⟨_,Both.cut t h l⟩
  add := by
    rintro _ _ _ _ t _ ⟨_,h⟩ _ ⟨_,l⟩
    exact ⟨_,Both.add t h l⟩
  split := by
    intro _ _ _ _ _ t s f
    have c := (place A p).map_mem' t s f
    constructor
    · rintro _ ⟨_,h⟩
      exact ⟨_,(h.pair.map t).both e (c.1 _ h.lat)⟩
    · rintro _ ⟨_,h⟩
      exact ⟨_,(MatchAt.split t s f h.pair).both e (c.2 _ h.lat)⟩
  sum := by
    rintro _ _ _ _ _ ⟨_,h⟩ _ ⟨_,l⟩
    exact ⟨_,(h.pair.direct l.pair).both e ((place A p).directSum_mem _ h.lat _ l.lat)⟩
  closed _ _ h t := Both.complete e h (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr t)
  shift := by rintro s _ _ _ ⟨_,h⟩; exact ⟨_,h.scale s⟩
  zero j _ := ⟨_,MatchAt.zero A B p j⟩
  map := by rintro _ _ _ _ t _ ⟨_,h⟩; exact ⟨_,h.map t⟩
  pull := by
    rintro _ _ _ _ t _ ⟨_,h⟩ _ ⟨_,l⟩
    exact ⟨_,MatchAt.pull t h l⟩
  diag := by
    rintro _ _ _ _ _ ⟨_,h⟩ _ ⟨_,l⟩
    exact ⟨_,h.direct l⟩
  scale := by rintro s _ _ _ ⟨_,h⟩; exact ⟨_,h.scale s⟩
  thicken := by rintro s _ _ _ ⟨_,h⟩; exact ⟨_,h.real s⟩
  limit _ h c := MatchAt.limit e h c
  points S := ⟨_,MatchAt.point p (RankComparison.geometric e.rational) S⟩
  action := by rintro g _ _ _ ⟨_,h⟩; exact ⟨_,h.action g⟩

theorem total (m : MinimalSystems.Minimal A) (e : Equal A B p) {X : (place A p).Sub i}
    (x : X ∈ (place A p).C i) : ∃! Y, MatchAt A B p X Y := by
  have h : X ∈ (projection e).cl i := by
    rw [((m.2.2 p).1.1 (projection e) i).2]
    exact x
  obtain ⟨Y,k⟩ := h
  exact ⟨Y,k,fun _ l => l.unique e k⟩

end HeightTest
