module

public import UnaryHeights.Rebuilding.Tests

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

variable (u : Data A (rebuild B))

def forget (p : Nat.Primes) : LocalFrame A B p where
  j X := (base B p).frame.read ((u.j p).j X)
  zero := by
    intro i _
    rw [(u.j p).zero]
    exact (congrArg (base B p).frame.read ((base B p).frame.zero i).symm).trans
      ((base B p).frame.read_eq ((place B p).bot_mem' i))
  add := by
    intro i _ X Y x y
    obtain ⟨P,v,e⟩ := inclusion_full B p i _ ((u.respects p).into x)
    obtain ⟨Q,w,l⟩ := inclusion_full B p i _ ((u.respects p).into y)
    rw [(u.j p).add x y,← e,← l,← ((inclusion B).j p).add v w]
    exact ((base B p).frame.read_eq (((place B p).C i).sup_mem v w)).trans
      (congrArg₂ (· ⊔ ·) ((base B p).frame.read_eq v).symm ((base B p).frame.read_eq w).symm)
  image := by
    intro i k _ _ t X x
    obtain ⟨P,v,e⟩ := inclusion_full B p i _ ((u.respects p).into x)
    rw [(u.j p).image t x,← e,← ((inclusion B).j p).image t v]
    exact ((base B p).frame.read_eq ((place B p).map_mem_C _ _ v)).trans
      (congrArg (Sub.map t) ((base B p).frame.read_eq v).symm)
  pull := by
    intro i k _ _ t X Y x y
    obtain ⟨P,v,e⟩ := inclusion_full B p i _ ((u.respects p).into x)
    obtain ⟨Q,w,l⟩ := inclusion_full B p k _ ((u.respects p).into y)
    rw [(u.j p).pull t x y,← e,← l,← ((inclusion B).j p).pull t v w]
    exact ((base B p).frame.read_eq ((place B p).inf_comap_mem_C _ _ v _ w)).trans
      (congrArg₂ (· ⊓ ·) ((base B p).frame.read_eq v).symm
        (congrArg (Sub.comap t) ((base B p).frame.read_eq w).symm))
  rel := by
    intro i _ X Y x y
    obtain ⟨P,v,e⟩ := inclusion_full B p i _ ((u.respects p).into x)
    obtain ⟨Q,w,l⟩ := inclusion_full B p i _ ((u.respects p).into y)
    rw [← (u.j p).rel x y,← e,← l,((inclusion B).j p).rel v w]
    exact congrArg₂ (place B p).rel ((base B p).frame.read_eq v) ((base B p).frame.read_eq w)

theorem read (p : Nat.Primes) {i} [Fintype i] {X : (place A p).Sub i} {Y : (place B p).Sub i}
    (y : Y ∈ (place B p).C i) (e : (u.j p).j X = ((inclusion B).j p).j Y) :
    (u.forget p).j X = Y :=
  (congrArg (base B p).frame.read e).trans ((base B p).frame.read_eq y)

def descend : Data A B where
  z := u.z
  globalLaw := u.globalLaw
  j := u.forget
  respects p := by
    have c := u.respects p
    have j := (inclusion B).respects p
    refine ⟨?_,u.read p ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem (c.unit.trans j.unit.symm),?_,?_⟩
    · intro i _ X x
      obtain ⟨Y,y,e⟩ := inclusion_full B p i _ (c.into x)
      rw [u.read p y e.symm]
      exact y
    · intro s i _ X x
      obtain ⟨Y,y,e⟩ := inclusion_full B p i _ (c.into x)
      rw [u.read p y e.symm]
      apply u.read p ((place B p).scale_mem_C _ _ y)
      rw [c.scale s x,← e,j.scale s y]
    · intro g i _ X x
      obtain ⟨Y,y,e⟩ := inclusion_full B p i _ (c.into x)
      rw [u.read p y e.symm]
      apply u.read p ((B.localAct p).mem _ _ y)
      rw [c.action g x,← e,j.action g y]
  point p i _ S := u.read p (Modify.cl B p _) (u.point p i S)
  lat := by
    intro p i _ X x
    obtain ⟨Y,y,e⟩ := u.lat p i X x
    have eq : ((inclusion B).j p).j Y = (u.j p).j X := e
    rw [u.read p ((place B p).L_le_C _ y) eq.symm]
    exact y
end Data

end CoveredGeometry
