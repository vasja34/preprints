module

public import UnaryHeights.Extensions.Pull

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Modify
open MarkedSystem MinimalSystems
variable (A : ArithmeticGaussianGeometry) (w : Atlas A) (p : Nat.Primes) {i k : Type} [Fintype i] [Fintype k]

def pullback (R : Allowed (raw A w) p) : Allowed A p where
  toPair := (F A w p).backward R.toPair
  points S := ⟨cl A p S,R.points S⟩
  action g _ _ _ h := ⟨(A.localAct p).mem g _ h.1,by
    rw [← (F A w p).move_j (A.localAct p) g h.1]
    exact R.action g _ h.2⟩

variable (m : Minimal A)
include m

theorem unchanged (R : Allowed (raw A w) p) (i : Type) [Fintype i] :
    R.lat i = (place (raw A w) p).L i ∧ R.cl i = (place (raw A w) p).C i := by
  have e := (m.2.2 p).1.1 (pullback A w p R) i
  constructor
  · refine le_antisymm (R.small i) ?_
    rintro _ ⟨X,x,rfl⟩
    have g : X ∈ (pullback A w p R).lat i := by rw [e.1]; exact x
    exact g.2
  · refine le_antisymm (R.inside i) ?_
    rintro _ ⟨X,x,rfl⟩
    have g : X ∈ (pullback A w p R).cl i := by rw [e.2]; exact x
    exact g.2

theorem retains {X : (place A p).Sub i} (x : X ∈ (place A p).C i) :
    (F A w p).j X ∈ (small (raw A w) p).C i := by
  change (F A w p).j X ∈ (LocalCore.least (raw A w) p).cl i
  rw [(unchanged A w p m _ i).2]
  exact (F A w p).mem_c x

omit m in
abbrev up (U : (place (reduced A w) p).Sub i) := (inclusion (raw A w) p).app i U

omit m in
def down (X : (place A p).Sub i) : (place (reduced A w) p).Sub i :=
  Domain.back (small (raw A w) p) ((F A w p).j X)

theorem round {X : (place A p).Sub i} (x : X ∈ (place A p).C i) :
    up A w p (down A w p X) = (F A w p).j X :=
  Domain.up_back (small (raw A w) p) (retains A w p m x)

omit m in
theorem up_injective : Function.Injective (up A w p (i:=i)) :=
  Domain.inject (small (raw A w) p)

theorem exact_c (Y : (place (reduced A w) p).Sub i) :
    Y ∈ (place (reduced A w) p).C i ↔ ∃ X ∈ (place A p).C i, down A w p X = Y := by
  change up A w p Y ∈ (LocalCore.least (raw A w) p).cl i ↔ _
  rw [(unchanged A w p m _ i).2]
  constructor
  · rintro ⟨X,x,e⟩
    exact ⟨X,x,up_injective A w p ((round A w p m x).trans e)⟩
  · rintro ⟨X,x,rfl⟩
    exact ⟨_,x,(round A w p m x).symm⟩

theorem exact_l (Y : (place (reduced A w) p).Sub i) :
    Y ∈ (place (reduced A w) p).L i ↔ ∃ X ∈ (place A p).L i, down A w p X = Y := by
  change up A w p Y ∈ (LocalCore.least (raw A w) p).lat i ↔ _
  rw [(unchanged A w p m _ i).1]
  constructor
  · rintro ⟨X,x,e⟩
    exact ⟨X,x,up_injective A w p ((round A w p m ((place A p).L_le_C _ x)).trans e)⟩
  · rintro ⟨X,x,rfl⟩
    exact ⟨_,x,(round A w p m ((place A p).L_le_C _ x)).symm⟩

end Modify
end LocalExtensions
