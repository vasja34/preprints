-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.BelowKillAckMembershipKillData
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.BinaryGaussianModel

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

def aevalIffEvalIff (x : PartitionPath BinaryIndex) (y : ℝ) : PartitionPath BinaryIndex := if y ≤ 0 then PartitionPath.zero else x.dilate y

def TagCondition (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : Prop := x.IsNonnegativeFiltration ∧ x.IsFiltrationOn I

def valuationBoundAevalIff (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : ℝ := √(PartitionPath.entropyProfilePairing I x x)

structure MatrixMoveTagData (r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  matrixTagMatrixIccData : r.LocSubmoduleConditionScalarSubmoduleMaps
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (SampleSpace BinaryIndex)), (∀ k, (b k).c.IsNonnegativeFiltration) → (∀ i, (a i).c.IsNonnegativeFiltration) → IsRenaming g →
    r.N (Tag.map (PartitionPath.move g) ∘ b) (Tag.map (PartitionPath.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset BinaryIndex) (x : Bool → PartitionPath BinaryIndex), (∀ j, (x j).IsNonnegativeFiltration) → PartitionPath.OnCommonChain I (x false) (x true) →
    EuclideanSpaceInnerCondition r (fun j => aevalIffEvalIff (x j)) (fun j => aevalIffEvalIff (x j)) fun j j' => PartitionPath.entropyProfilePairing I (x j) (x j')
  add : ∀ (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex), TagCondition I x → TagCondition I' x' → Disjoint I I' →
    EuclideanSpaceInnerCondition r (fun j => aevalIffEvalIff (![x, x', x.add x'] j)) (fun j => aevalIffEvalIff (![x, x', x.add x'] j))
      !![PartitionPath.entropyProfilePairing I x x, 0, PartitionPath.entropyProfilePairing I x x;
        0, PartitionPath.entropyProfilePairing I' x' x', PartitionPath.entropyProfilePairing I' x' x';
        PartitionPath.entropyProfilePairing I x x, PartitionPath.entropyProfilePairing I' x' x', PartitionPath.entropyProfilePairing I x x + PartitionPath.entropyProfilePairing I' x' x']

structure InjectiveIdentityMatrixAgreeTagData (r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) (I : Finset BinaryIndex) : Type 1 where
  C : Type
  R : Type
  r : CardMonoCondition C R
  pc : PartitionPath BinaryIndex → C
  pr : PartitionPath BinaryIndex → R
  injectiveIdentity : PartitionPath BinaryIndex → ℝ → C
  sτ : PartitionPath BinaryIndex → ℝ → R
  matrixTagMatrixIccData : r.LocSubmoduleConditionScalarSubmoduleMaps
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ), (∀ k, TagCondition I (b k).c) → (∀ i, TagCondition I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, TagCondition I x → 0 < valuationBoundAevalIff I x →
    BelowKillAckMembershipKillData r (pc PartitionPath.zero) (fun y => pr (aevalIffEvalIff x y)) (valuationBoundAevalIff I x) b (injectiveIdentity x b)
  target : ∀ x b, TagCondition I x → 0 < valuationBoundAevalIff I x →
    BelowKillAckMembershipKillDataTaggedFunctionalRealization r (pr PartitionPath.zero) (fun y => pc (aevalIffEvalIff x y)) (valuationBoundAevalIff I x) b (sτ x b)
  extend_cond_eq_exp : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c : ℝ), 0 ≤ c →
    (∀ i, a i = pc PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBoundAevalIff I x ∧ a i = injectiveIdentity x b) →
    (r.N (fun _ : ρ => ⟨pr PartitionPath.zero, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc PartitionPath.zero, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr PartitionPath.zero, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ
  aeval_iff_eval_distinct_condition : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c : ℝ), 0 ≤ c →
    (∀ k, b k = pr PartitionPath.zero ∨ ∃ x β, TagCondition I x ∧ 0 < valuationBoundAevalIff I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr PartitionPath.zero, 0⟩) (fun _ : ρ => ⟨pc PartitionPath.zero, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc PartitionPath.zero, 0⟩) v + Fintype.card ρ

structure MatrixTagMatrixData (r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) (I I' : Finset BinaryIndex) : Type 1 where
  A : InjectiveIdentityMatrixAgreeTagData r₀ I
  B : InjectiveIdentityMatrixAgreeTagData r₀ I'
  r : CardMonoCondition (A.C × B.C) (A.R × B.R)
  matrixTagMatrixIccData : r.LocSubmoduleConditionScalarSubmoduleMaps
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ), (∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2) →
    (∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  aeval_iff_evaluation_of_tags : ∀ x b u', TagCondition I x → 0 < valuationBoundAevalIff I x → r.TagMatrixCondition (A.injectiveIdentity x b, u') (A.pc PartitionPath.zero, u')
  aeval_iff_gaussian_models : ∀ x b u, TagCondition I' x → 0 < valuationBoundAevalIff I' x → r.TagMatrixCondition (u, B.injectiveIdentity x b) (u, B.pc PartitionPath.zero)
  extend_cond_aeval_iff_adjoin_identity : ∀ x b τ', TagCondition I x → 0 < valuationBoundAevalIff I x → r.TagMatrixConditionTagPreorder (A.sτ x b, τ') (A.pr PartitionPath.zero, τ')
  extend_cond_aeval_iff_planar_tensor_families : ∀ x b τ, TagCondition I' x → 0 < valuationBoundAevalIff I' x → r.TagMatrixConditionTagPreorder (τ, B.sτ x b) (τ, B.pr PartitionPath.zero)

abbrev subAevalIff {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (ρ : PreorderSubMonotoneTagData r) (x : PartitionPath BinaryIndex) (c b : ℝ) : ρ.Sub Unit :=
  ρ.aevalEqRange ⟨PartitionPath.zero, 0⟩ (aevalIffEvalIff x) c b

structure AevalIffStepReadTagData {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (ρ : PreorderSubMonotoneTagData r) where
  W : SubReadSurjReadData ρ.M (ρ.U ⟨PartitionPath.zero, 0⟩ ⊔ ρ.K ⟨PartitionPath.zero, 0⟩) (ρ.K ⟨PartitionPath.zero, 0⟩)
  F : PartitionPath BinaryIndex → W.N.F
  step : ∀ x, x.IsNonnegativeFiltration → ∀ b, (F x).step b = W.read Unit (subAevalIff ρ x 0 b)

def aevalIffGaussianModels (r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ) (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨PartitionPath.zero, 0⟩) (fun i => ⟨aevalIffEvalIff (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end ArithmeticProofFramework.FlatRealization
