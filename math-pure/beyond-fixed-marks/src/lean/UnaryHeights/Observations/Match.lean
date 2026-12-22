module

public import UnaryHeights.Observations.Action

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

structure MatchAt (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) {i} [Fintype i]
    (X : (place A p).Sub i) (Y : (place B p).Sub i) : Prop where
  left : X ∈ (place A p).C i
  right : Y ∈ (place B p).C i
  tubes : ∀ n : ℕ, Both A B p ((place A p).subInProof n X) ((place B p).subInProof n Y)
variable {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}
variable {U : (place A p).Sub k} {V : (place B p).Sub k}

theorem Both.pair (h : Both A B p X Y) : MatchAt A B p X Y :=
  ⟨(place A p).L_le_C _ h.lat,(place B p).L_le_C _ h.flip.lat,fun n => h.tube n⟩

theorem absorb {T : ClosedSubmoduleSystem} {s r : ℝ} (l : s ≤ r) (Z : T.Sub i) :
    T.subInProof s (T.subInProof r Z) = T.subInProof s Z := by
  unfold subInProof
  rw [sup_assoc,sup_eq_right.mpr (sub_add_cancel_sub_nonneg_le l h_ss_identity_mem)]

theorem shrink {T : ClosedSubmoduleSystem} {Z : T.Sub i} (z : Z ∈ T.L i) :
    Tendsto (fun n : ℕ => T.subInProof n Z) atTop (𝓝 Z) := by
  apply EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((T.tails _ z).comp tendsto_natCast_atTop_atTop) (fun _ => zero_le) fun n => ?_
  simp only [Function.comp_apply,subInProof,T.rel_sup_left,T.rel_eq_zero_of_le le_sup_left,add_zero]
  exact le_add_self

namespace MatchAt
theorem flip (h : MatchAt A B p X Y) : MatchAt B A p Y X :=
  ⟨h.right,h.left,fun n => (h.tubes n).flip⟩

theorem rel (e : Equal A B p) (h : MatchAt A B p X Y) (l : MatchAt A B p X' Y') :
    (place A p).rel X X' = (place B p).rel Y Y' := by
  rw [StrictSupLeSupRightTheory.rel_identity_shift_add_bot_mem h.left l.left,StrictSupLeSupRightTheory.rel_identity_shift_add_bot_mem h.right l.right]
  exact iSup_congr fun n => (h.tubes n).rel e (l.tubes n)

theorem order (e : Equal A B p) (h : MatchAt A B p X Y) (l : MatchAt A B p X' Y') :
    X ≤ X' ↔ Y ≤ Y' :=
  ⟨fun a => (place B p).strict ((h.rel e l).symm.trans ((place A p).rel_eq_zero_of_le a)),
   fun a => (place A p).strict ((h.rel e l).trans ((place B p).rel_eq_zero_of_le a))⟩

theorem unique (e : Equal A B p) (h : MatchAt A B p X Y) (l : MatchAt A B p X Y') :
    Y = Y' := le_antisymm ((h.order e l).mp le_rfl) ((l.order e h).mp le_rfl)

theorem lat (e : Equal A B p) (h : MatchAt A B p X Y) (x : X ∈ (place A p).L i) :
    Y ∈ (place B p).L i := by
  rw [rel_iff h.right,← (Both.base A B p i).pair.rel e h]
  exact ((place A p).fin _ x).2

theorem both (e : Equal A B p) (h : MatchAt A B p X Y) (x : X ∈ (place A p).L i) :
    Both A B p X Y := Both.lim h.tubes (shrink x) (shrink (h.lat e x))

theorem real (h : MatchAt A B p X Y) (s : ℝ) :
    Both A B p ((place A p).subInProof s X) ((place B p).subInProof s Y) := by
  obtain ⟨n,l⟩ := exists_nat_ge s
  simpa only [absorb l] using (h.tubes n).tube s
end MatchAt

end HeightTest
