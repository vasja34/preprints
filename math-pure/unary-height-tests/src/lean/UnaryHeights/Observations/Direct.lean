module

public import UnaryHeights.Observations.Inverse

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

namespace Direct
variable (m : MinimalSystems.Minimal A) (a : CoveredGeometry.Divisible A)
    (d : CoveredGeometry.Data A B) (b : CoveredGeometry.Divisible B)
theorem self_bijective (m : MinimalSystems.Minimal A) (a : CoveredGeometry.Divisible A)
    (p : Nat.Primes) (i : Type) [Fintype i] :
    Function.Bijective (((Data.self A).atPrime a p).app i) :=
  (Data.self A).bijective a m (fun _ _ _ X x => ⟨X,x,rfl⟩) p i

def transfer (m : MinimalSystems.Minimal A) (a : CoveredGeometry.Divisible A)
    (d : CoveredGeometry.Data A B) (b : CoveredGeometry.Divisible B) (p : Nat.Primes) : MapAt A B p :=
  (d.atPrime b p).comp (Inverse.hom ((Data.self A).atPrime a p) (self_bijective m a p))

theorem agrees {X : (place A p).Sub i} (x : X ∈ (place A p).C i) :
    (transfer m a d b p).app i X = (d.j p).j X := by
  have v : ((Data.self A).atPrime a p).app i (((Data.inclusion A).j p).j X) = X :=
    (Data.self A).agreed a p x
  unfold transfer
  rw [Hom.app_identity_order_on_submodules]
  conv_lhs => rw [← v]
  rw [Inverse.left,d.agreed b p x]

theorem metric (p : Nat.Primes) (i : Type) [Fintype i] (X Y : (place A p).Sub i) :
    (place B p).rel ((transfer m a d b p).app i X) ((transfer m a d b p).app i Y) =
      (place A p).rel X Y := by
  unfold transfer
  rw [Hom.app_identity_order_on_submodules,Hom.app_identity_order_on_submodules,d.metric,← (Data.self A).metric a p,Inverse.right,Inverse.right]

theorem laws (p : Nat.Primes) : Respects A B p (transfer m a d b p) := by
  refine ⟨from_rel (metric m a d b p),?_,?_,?_,?_⟩
  · rw [agrees m a d b ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem,(d.respects p).unit]
  · intro i _ X x
    rw [agrees m a d b x]
    exact (d.respects p).into x
  · intro s i _ X x
    rw [agrees m a d b ((place A p).scale_mem_C s _ x),agrees m a d b x,(d.respects p).scale s x]
  · intro g i _ X x
    rw [agrees m a d b ((A.localAct p).mem _ _ x),agrees m a d b x,(d.respects p).action g x]

def triple (m : MinimalSystems.Minimal A) (a : CoveredGeometry.Divisible A)
    (d : CoveredGeometry.Data A B) (b : CoveredGeometry.Divisible B) : Triple A B := (d.z,transfer m a d b)

theorem embed : Embeds A B (triple m a d b) := by
  refine ⟨⟨d.globalLaw.1,fun p => ⟨laws m a d b p,?_⟩⟩,
    fun p => ⟨d.globalLaw.2 p,metric m a d b p,?_⟩⟩
  · intro i _ S
    exact (agrees m a d b (Modify.cl A p S)).trans (d.point p i S)
  · intro i _ X x
    exact (agrees m a d b ((place A p).L_le_C _ x)).symm ▸ d.lat p i X x

theorem full (n : MinimalSystems.Minimal B) (f : d.Full) : EquivalentAt A B (triple m a d b) :=
  ⟨embed m a d b,fun l j _ => (d.bijective b n f l j).comp
    (Inverse.bijective _ (self_bijective m a l) j)⟩
end Direct

end HeightTest
