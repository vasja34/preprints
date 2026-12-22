module

public import UnaryHeights.Rebuilding.Reform

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

open MinimalSystems RankComparison
def base (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : Base := ⟨place A p,p,A.subgroup_equiv_prod p⟩
def atlas (A : ArithmeticGaussianGeometry) : Atlas A where
  N p := (base A p).space
  f p := (base A p).frame

def rebuild (A : ArithmeticGaussianGeometry) := Modify.raw A (atlas A)
abbrev Ωᵤ := rebuild Ω
def Exhaustive (A : ArithmeticGaussianGeometry) : Prop := ∀ p, Covered (place A p)
def Internal (A : ArithmeticGaussianGeometry) : Prop := Result A ∧ Exhaustive A

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
theorem carrier : (place (rebuild A) p).W = ↥(Inside.U (place A p)) := rfl
theorem all_points (A : ArithmeticGaussianGeometry) : Exhaustive (rebuild A) := fun q => (base A q).covered
theorem detects_all : Seen (place (rebuild A) p) := (base A p).seen

theorem minimal (m : Minimal A) : Minimal (rebuild A) := by
  have c := Modify.certified A (atlas A) m.1
  exact ⟨c,rational_all _,fun l =>
    ⟨⟨Modify.unchanged A (atlas A) l m,(base A l).minimal⟩,special_all c l⟩⟩

theorem arithmetic (m : Minimal A) : Internal (rebuild A) :=
  ⟨MinimalSystems.complete (minimal A m),all_points A⟩

theorem readings (q : Probe) : RankComparison.read A p q = RankComparison.read (rebuild A) p q := by
  unfold RankComparison.read
  rw [← IntegralRealization.forced,← IntegralRealization.forced]
  rfl

theorem covers_internal (m : Minimal A) :
    Internal (rebuild A) ∧ (∃! z, Global A (rebuild A) z) := by
  have g := arithmetic A m
  refine ⟨g,(global_iff m.1.2.1 g.1.1.1.2.1).mp ?_⟩
  intro l q r
  rw [readings A l q,readings A l r]
  exact id

theorem witness : Internal Ωᵤ ∧ (∃! z, Global Ω Ωᵤ z) := covers_internal Ω realized
theorem existence : ∃ A : ArithmeticGaussianGeometry, Internal A := ⟨Ωᵤ,witness.1⟩
theorem rational (h : Exhaustive A) : Nontrivial (place A p).W ∧
    ∃! _m : Module ℚ (place A p).W, True := by
  have full : U (place A p) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨D,d,m⟩ := h p (fun _ => x)
    exact ⟨D,d,m⟩
  obtain ⟨u,v⟩ := (LocalExtensions.internal A p).2.1.exists
  have e : (place A p).W ≃+ U (place A p) :=
    { toFun := fun x => ⟨x,by rw [full]; trivial⟩
      invFun := fun x => x.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have := (LocalExtensions.internal A p).1
  exact ⟨e.toEquiv.nontrivial, e.module ℚ,trivial,fun _ _ => Subsingleton.elim _ _⟩

theorem flat (h : Exhaustive A) (q : Nat.Primes) :
    LocalExtensions.ker (place A p).toMeasuredSubmoduleSystem q = 0 ∧ defect (place A p).toMeasuredSubmoduleSystem q = 0 :=
  detected (A.subgroup_equiv_prod p) (from_cover (h p)) q

end CoveredGeometry
