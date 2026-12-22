-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GaussianGeometry

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace L2Filtration
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def StepConditionFiltrationStepCardinality (x y : L2Filtration L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem StepConditionFiltrationStepCardinality.dist_identity_filtration_step_cardinality {x y : L2Filtration L} (h : StepConditionFiltrationStepCardinality f x y) :
    dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = dist x y := by
  have h' : ∀ a b, val (f (y.step a) ⊓ f (x.step b)) = val (y.step a ⊓ x.step b) := fun a b => by
    rw [inf_comm, h b a, inf_comm]
  simp only [dist_eq_ioi, integratedRelativeRank, RealValuedLattice.rel, step_identity_l2_filtrations, hvImpl, h _ _, h']

theorem StepConditionFiltrationStepCardinality.dist_identity_eq {x y : L2Filtration L} (h : StepConditionFiltrationStepCardinality f x y) :
    mapRankPreserving f hvImpl ht (x ⊞₂ y) = mapRankPreserving f hvImpl ht x ⊞₂ mapRankPreserving f hvImpl ht y :=
  lipschitz_with_matrix_eq f hvImpl ht (h.dist_identity_filtration_step_cardinality hvImpl ht)

include hvImpl ht in
theorem StepConditionFiltrationStepCardinality.step_condition {x y : L2Filtration L} (h : StepConditionFiltrationStepCardinality f x y) (t : ℝ≥0) : StepConditionFiltrationStepCardinality f (t • x) y := fun a b => by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [arithmetic_action_left_mul_matrix, eval_iff_eq_const, const_eq_bot]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, hvImpl]
    · rw [bot_identity_comp_step f hvImpl, bot_inf_eq, bot_inf_eq, CompleteRankLattice.val_bot, CompleteRankLattice.val_bot]
  · rw [step_bound_in_proof ne, h]
end L2Filtration

namespace GaussianGeometry
variable {K K' : Type} [Field K] [Field K'] (A : GaussianGeometry K)

structure SubSubgroupEquivTopPairData (N : FiniteMassSubmoduleSystem.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N) : Prop where
  logLeNatAbs : ∀ S, FiniteMassSubmoduleSystem.rank (f S) = FiniteMassSubmoduleSystem.rank S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → L2Filtration.StepConditionFiltrationStepCardinality f (A.F x) (A.F x')
  power : ∀ {m} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ), (∀ i j, (x i j).IsFiltrationOn (c.I j)) →
    FiniteMassSubmoduleSystem.rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      FiniteMassSubmoduleSystem.rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
        (f ((A.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))))

variable {A} {N : FiniteMassSubmoduleSystem.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N} (h : A.SubSubgroupEquivTopPairData N f b)

def SubSubgroupEquivTopPairData.cardIdentity : GaussianGeometry K' where
  M := N
  mass := by rw [FiniteMassSubmoduleSystem.mass, ← h.top, h.logLeNatAbs, ← A.mass, FiniteMassSubmoduleSystem.mass]
  F x := L2Filtration.mapRankPreserving f h.logLeNatAbs h.top (A.F x)
  act := b.toAction
  rank_act := b.logLeNatAbs
  act_step_eq_step_move g x a hx := (h.act g _).trans (congrArg f (A.act_step_eq_step_move g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a a' => (h.pair x x' hx hx' a a').trans (e a a')⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, L2Filtration.lipschitz_with_mk_one_eq]
  add I I' x x' hx hx' hd := by rw [A.add I I' x x' hx hx' hd, (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).dist_identity_eq]
  lift ϱ I x hx := by
    rw [A.lift ϱ I x hx, ((h.pair _ x ⟨I, PartitionPath.zero_le_one_move le_rfl⟩ ⟨I, hx⟩).step_condition h.logLeNatAbs h.top ϱ).dist_identity_eq,
      L2Filtration.lipschitz_with_mk_one_eq]
  dist_lift ϱ I x x' hx hx' := by
    rw [(h.pair _ _ ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩).dist_identity_filtration_step_cardinality h.logLeNatAbs h.top,
      (h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).dist_identity_filtration_step_cardinality h.logLeNatAbs h.top,
      A.dist_lift ϱ I x x' hx hx']
  power := h.power

end GaussianGeometry

end ArithmeticProofFramework
