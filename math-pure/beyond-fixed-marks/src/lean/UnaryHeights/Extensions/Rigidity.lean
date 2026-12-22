module

public import UnaryHeights.Extensions.Fibre

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Preserves
open MinimalSystems
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {b c : LocalFrame A B p}
  (h : Preserves A B p b) (k : Preserves A B p c)

def Marks (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (b c : LocalFrame A B p) :=
  ∀ i [Fintype i] (X : A.M.Sub i), b.j (A.realize p X) = c.j (A.realize p X)

def locus (hb : Preserves A B p b) (hc : Preserves A B p c) (z : Marks A B p b c) :
    Allowed A p where
  lat i _ := equal b c ((place A p).L i) ((place A p).L_le_C i)
  cl i _ := equal b c ((place A p).C i) le_rfl
  small _ _ _ x := x.1
  inside _ _ _ x := x.1
  sub i _ _ x := ⟨(place A p).L_le_C i x.1,x.2⟩
  basic i _ := ⟨(place A p).pow_mem i,(hb.power i).trans (hc.power i).symm⟩
  inv t _ x _ y := ⟨(ambient A p).inv t _ x.1 _ y.1,by
    have u := (place A p).L_le_C _ x.1
    have v := (place A p).L_le_C _ y.1
    rw [b.pull t u v,c.pull t u v,x.2,y.2]⟩
  add t X x Y y := ⟨(ambient A p).add t _ x.1 _ y.1,by
    rw [b.add_map t ⟨X,x.1⟩ ⟨Y,y.1⟩,c.add_map t ⟨X,x.1⟩ ⟨Y,y.1⟩]
    change (b.j X).map t ⊔ b.j Y = (c.j X).map t ⊔ c.j Y
    rw [x.2,y.2]⟩
  split := by
    intro i j _ _ _ t s e
    constructor
    · intro X x
      have a := (place A p).L_le_C _ x.1
      exact ⟨((ambient A p).split t s e).1 _ x.1,by rw [b.image t a,c.image t a,x.2]⟩
    · intro X x
      have a := (place A p).L_le_C _ x.1
      exact ⟨((ambient A p).split t s e).2 _ x.1,by rw [b.split t s e a,c.split t s e a,x.2]⟩
  sum _ x _ y := ⟨(ambient A p).sum _ x.1 _ y.1,by
    have u := (place A p).L_le_C _ x.1
    have v := (place A p).L_le_C _ y.1
    rw [b.direct u v,c.direct u v,x.2,y.2]⟩
  closed := by
    intro i _ S X s d
    have a := fun n => (s n).1
    have u := (place A p).closed S X a d
    exact ⟨u,tendsto_nhds_unique (seq b S a u d)
      ((seq c S a u d).congr' (Filter.Eventually.of_forall fun n => (s n).2.symm))⟩
  shift t _ _ _ x := ⟨h_s_tendsto_mem t x.1,by
    have a := (place A p).L_le_C _ x.1
    rw [hb.scale _ a,hc.scale _ a,x.2]⟩
  zero i _ := ⟨(ambient A p).zero i,(b.zero i).trans (c.zero i).symm⟩
  map t _ x := ⟨(ambient A p).map t _ x.1,by rw [b.image t x.1,c.image t x.1,x.2]⟩
  pull t _ x _ y := ⟨(ambient A p).pull t _ x.1 _ y.1,by
    rw [b.pull t x.1 y.1,c.pull t x.1 y.1,x.2,y.2]⟩
  diag _ x _ y := ⟨(ambient A p).diag _ x.1 _ y.1,by
    rw [b.direct x.1 y.1,c.direct x.1 y.1,x.2,y.2]⟩
  scale t _ _ _ x := ⟨(ambient A p).scale t _ x.1,by rw [hb.scale _ x.1,hc.scale _ x.1,x.2]⟩
  thicken t _ _ _ x := ⟨(ambient A p).thicken t _ x.1,by rw [hb.tube t x.1,hc.tube t x.1,x.2]⟩
  limit := by
    intro i _ S s e
    obtain ⟨X,m,r⟩ := (ambient A p).limit S (fun n => (s n).1) e
    exact ⟨X,⟨m,hb.towers hc m (fun n => by rw [r]; exact (s n).2)⟩,r⟩
  points S := ⟨(ambient A p).points S,z _ S⟩
  action g _ _ _ x := ⟨(ambient A p).action g _ x.1,by rw [hb.action _ x.1,hc.action _ x.1,x.2]⟩

include h k in
theorem unique (m : Minimal A) (z : Marks A B p b c) {i} [Fintype i]
    {X : (place A p).Sub i} (x : X ∈ (place A p).C i) : b.j X = c.j X := by
  have g : X ∈ (locus h k z).cl i := by
    rw [((m.2.2 p).1.1 (locus h k z) i).2]
    exact x
  exact g.2

end Preserves
end LocalExtensions
