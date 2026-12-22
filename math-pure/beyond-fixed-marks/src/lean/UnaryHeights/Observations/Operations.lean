module

public import UnaryHeights.Observations.Match

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

namespace MatchAt
variable {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}
variable {U : (place A p).Sub k} {V : (place B p).Sub k}

theorem zero (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (i : Type) [Fintype i] :
    MatchAt A B p (⊥ : (place A p).Sub i) ⊥ := by
  refine ⟨(place A p).bot_mem' _,(place B p).bot_mem' _,fun n => ?_⟩
  simp only [subInProof,bot_sup_eq]
  exact (Both.base A B p i).scale n

theorem scale (h : MatchAt A B p X Y) (s : ℝ) :
    MatchAt A B p ((place A p).scale s X) ((place B p).scale s Y) := by
  refine ⟨(place A p).scale_mem_C s _ h.left,(place B p).scale_mem_C s _ h.right,fun n => ?_⟩
  rw [StrictSupLeSupRightTheory.sub_identity_sub_eq_app s _ h.left,StrictSupLeSupRightTheory.sub_identity_sub_eq_app s _ h.right]
  exact (h.real _).scale _

theorem sup (h : MatchAt A B p X Y) (l : MatchAt A B p X' Y') :
    MatchAt A B p (X ⊔ X') (Y ⊔ Y') := by
  refine ⟨((place A p).C i).sup_mem h.left l.left,((place B p).C i).sup_mem h.right l.right,
    fun n => ?_⟩
  unfold subInProof
  rw [sup_sup_distrib_right X X',sup_sup_distrib_right Y Y']
  exact (h.tubes n).sup (l.tubes n)

theorem action (h : MatchAt A B p X Y) (g : renamingGroup MixedAlphabetIndex) :
    MatchAt A B p ((A.localAct p).app g X) ((B.localAct p).app g Y) := by
  refine ⟨(A.localAct p).mem g X h.left,(B.localAct p).mem g Y h.right,fun n => ?_⟩
  rw [← action_tube g h.left,← action_tube g h.right]
  exact (h.tubes n).action g

theorem map (h : MatchAt A B p X Y) (t : Matrix k i ℤ) :
    MatchAt A B p (X.map t) (Y.map t) := by
  refine ⟨(place A p).map_mem_C t _ h.left,(place B p).map_mem_C t _ h.right,fun n => ?_⟩
  rw [image_tube,image_tube]
  exact (h.tubes n).add t ((Both.base A B p k).scale n)

theorem direct (h : MatchAt A B p X Y) (l : MatchAt A B p U V) :
    MatchAt A B p (X.directSum U) (Y.directSum V) := by
  classical
  rw [DepCondition.direct_sum_submodules_eq_matrix,DepCondition.direct_sum_submodules_eq_matrix]
  exact (h.map _).sup (l.map _)
end MatchAt

end HeightTest
