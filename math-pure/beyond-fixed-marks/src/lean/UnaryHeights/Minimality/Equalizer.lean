module

public import UnaryHeights.Minimality.Minimum

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem MarkedSystem MarkedSystem.LocalCore
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]

abbrev MapAt (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) :=
  Hom (place A p).toSubmoduleSystem (place B p).toSubmoduleSystem

-- Neither invertibility nor surjectivity is required.
structure Respects (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (f : MapAt A B p) : Prop where
  continuous : ∀ i [Fintype i], Continuous (f.app i)
  unit : f.app Unit (place A p).o = (place B p).o
  maps : ∀ {i} [Fintype i], ∀ X ∈ (place A p).C i, f.app i X ∈ (place B p).C i
  scale : ∀ t {i} [Fintype i], ∀ X ∈ (place A p).C i,
    f.app i ((place A p).scale t X) = (place B p).scale t (f.app i X)
  moves : ∀ g {i} [Fintype i], ∀ X ∈ (place A p).C i,
    f.app i ((A.localAct p).app g X) = (B.localAct p).app g (f.app i X)

variable {f g : MapAt A B p}

theorem from_rel (e : ∀ i [Fintype i] X Y,
    (place B p).rel (f.app i X) (f.app i Y) = (place A p).rel X Y)
    (k : Type) [Fintype k] : Continuous (f.app k) := by
  have iso : Isometry (f.app k) := fun X Y => by
    rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,e,e]
  exact iso.continuous

theorem base (a : Respects A B p f) (k : Type) [Fintype k] :
    f.app k ((place A p).o.pow k) = (place B p).o.pow k := by
  rw [Hom.app_identity_measured_systems,a.unit]

theorem tube (a : Respects A B p f) (t : ℝ) (X : (place A p).Sub i) :
    f.app i ((place A p).subInProof t X) = (place B p).subInProof t (f.app i X) := by
  unfold subInProof
  rw [map_sup,a.scale t _ ((place A p).L_le_C i ((place A p).pow_mem i)),base a]

def equal (f g : MapAt A B p) (k : Type) [Fintype k] :
    Set ((place A p).Sub k) := {X | f.app k X = g.app k X}

theorem eq_ops (f g : MapAt A B p) :
    SubBotInfAppData (M := (place A p).toSubmoduleSystem) (equal f g) where
  bot _ _ := (map_bot _).trans (map_bot _).symm
  inf := by
    intro k _ X Y x y
    change f.app k _ = g.app k _
    rw [map_inf,map_inf,show f.app k X = g.app k X from x,show f.app k Y = g.app k Y from y]
  sup := by
    intro k _ X Y x y
    change f.app k _ = g.app k _
    rw [map_sup,map_sup,show f.app k X = g.app k X from x,show f.app k Y = g.app k Y from y]
  map := by
    intro k l _ _ t X x
    change f.app l _ = g.app l _
    rw [Hom.app_map,Hom.app_map,show f.app k X = g.app k X from x]
  comap := by
    intro k l _ _ t X x
    change f.app k _ = g.app k _
    rw [Hom.app_comap,Hom.app_comap,show f.app l X = g.app l X from x]

def cut (f g : MapAt A B p) (D : Sublattice ((place A p).Sub i)) :
    Sublattice ((place A p).Sub i) where
  carrier := {X | X ∈ D ∧ X ∈ equal f g i}
  supClosed' := fun _ x _ y => ⟨D.sup_mem x.1 y.1,(eq_ops f g).sup x.2 y.2⟩
  infClosed' := fun _ x _ y => ⟨D.inf_mem x.1 y.1,(eq_ops f g).inf x.2 y.2⟩

theorem diag {X : (place A p).Sub i} {Y : (place A p).Sub j}
    (x : X ∈ equal f g i) (y : Y ∈ equal f g j) : X.directSum Y ∈ equal f g (i ⊕ j) := by
  change f.app _ _ = g.app _ _
  rw [Hom.app_direct_sum,Hom.app_direct_sum,show f.app i X = g.app i X from x,show f.app j Y = g.app j Y from y]

theorem eq_closed (a : Respects A B p f) (b : Respects A B p g) (k : Type) [Fintype k] :
    IsClosed (equal f g k) := isClosed_eq (a.continuous k) (b.continuous k)

theorem eq_scale (a : Respects A B p f) (b : Respects A B p g) (t : ℝ)
    {X : (place A p).Sub i} (h : X ∈ (place A p).C i) (x : X ∈ equal f g i) :
    (place A p).scale t X ∈ equal f g i := by
  change f.app i _ = g.app i _
  rw [a.scale t X h,b.scale t X h,show f.app i X = g.app i X from x]

end MinimalSystems
