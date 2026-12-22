module

public import UnaryHeights.Rebuilding.Marked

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

def atPrime (d : Data A B) (h : Divisible B) (p : Nat.Primes) :
    MapAt (rebuild A) B p := (base A p).extension (d.j p) (h p)

theorem agreed (d : Data A B) (h : Divisible B) (p : Nat.Primes) {i} [Fintype i]
    {X : (place A p).Sub i} (x : X ∈ (place A p).C i) :
    (d.atPrime h p).app i (((inclusion A).j p).j X) = (d.j p).j X :=
  ((base A p).unique_extension (d.j p) (h p)).1 _ _ x

theorem metric (d : Data A B) (h : Divisible B) (p : Nat.Primes) :
    ∀ i [Fintype i] X Y, (place B p).rel ((d.atPrime h p).app i X) ((d.atPrime h p).app i Y) =
      (place (rebuild A) p).rel X Y :=
  ((base A p).unique_extension (d.j p) (h p)).2

theorem respects_all (d : Data A B) (h : Divisible B) (p : Nat.Primes) :
    Respects (rebuild A) B p (d.atPrime h p) := by
  have a := (inclusion A).respects p
  have c := d.respects p
  refine ⟨from_rel (d.metric h p),?_,?_,?_,?_⟩
  · rw [← a.unit,d.agreed h p ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem,c.unit]
  · intro i _ Y y
    obtain ⟨X,x,rfl⟩ := inclusion_full A p i Y y
    rw [d.agreed h p x]
    exact c.into x
  · intro s i _ Y y
    obtain ⟨X,x,rfl⟩ := inclusion_full A p i Y y
    rw [← a.scale s x,d.agreed h p x,d.agreed h p ((place A p).scale_mem_C _ _ x),c.scale s x]
  · intro g i _ Y y
    obtain ⟨X,x,rfl⟩ := inclusion_full A p i Y y
    rw [← a.action g x,d.agreed h p x,d.agreed h p ((A.localAct p).mem _ _ x),c.action g x]

def total (d : Data A B) (h : Divisible B) : Triple (rebuild A) B := (d.z,d.atPrime h)

theorem embed (d : Data A B) (h : Divisible B) : Embeds (rebuild A) B (d.total h) := by
  refine ⟨⟨d.globalLaw.1,fun p => ⟨d.respects_all h p,?_⟩⟩,
    fun p => ⟨d.globalLaw.2 p,d.metric h p,?_⟩⟩
  · intro i _ S
    exact (d.agreed h p (Modify.cl A p S)).trans (d.point p i S)
  · rintro i _ _ ⟨X,x,rfl⟩
    exact (d.agreed h p ((place A p).L_le_C i x)).symm ▸ d.lat p i X x

theorem bijective (d : Data A B) (h : Divisible B) (m : Minimal B) (s : d.Full)
    (p : Nat.Primes) (i : Type) [Fintype i] : Function.Bijective ((d.total h).2 p |>.app i) := by
  apply onto (M:=(place (rebuild A) p).toCompleteMeasuredSubmoduleSystem) (m.2.2 p).1 _ (d.metric h p)
  intro k _ Y y
  obtain ⟨X,x,rfl⟩ := s p k Y y
  exact ⟨_,d.agreed h p x⟩

end Data

end CoveredGeometry
