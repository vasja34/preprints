-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ReduceOrder
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.RPosMemPointIsBoundedData
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.NodePair

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B : Type} [Fintype B] [DecidableEq B]

structure NodePosSigmaData (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [hSubsetIdentityLength : Fintype A]
  [sigmaLength : DecidableEq A]
  [sigmaNodePosSigmaData : Fintype C]
  [sigmaDecidableEq : DecidableEq C]
  [sigmaAttribute : Fintype J]
  [sigmaConvexHullPerimeters : DecidableEq J]
  node : A → B
  pos : A → EuclideanPlane
  optionInProof : A → Option C
  hMapNodePair : C → B
  submatrixEqMul : J → A
  hMapPostNode : J → C
  normEqCastGt : J → EuclideanPlane
  γ : J → ℝ
  pt : B → Bool

attribute [instance] NodePosSigmaData.hSubsetIdentityLength NodePosSigmaData.sigmaLength NodePosSigmaData.sigmaNodePosSigmaData NodePosSigmaData.sigmaDecidableEq NodePosSigmaData.sigmaAttribute NodePosSigmaData.sigmaConvexHullPerimeters

namespace NodePosSigmaData
variable (D : NodePosSigmaData B)

def valuationIdentityLength (b : B) : Set EuclideanPlane := reduceOrder D.node D.pos b
def nodeDist (j : D.J) : B := D.node (D.submatrixEqMul j)
def lengthInProof (j : D.J) : ℝ := dist (D.pos (D.submatrixEqMul j)) (D.normEqCastGt j)
def filterAffineMap (i : D.C) : ℝ := ∑ j with D.hMapPostNode j = i, D.γ j
def filterDyadicCycleApproximation (j : D.J) (t : ℝ) : EuclideanPlane := AffineMap.lineMap (D.pos (D.submatrixEqMul j)) (D.normEqCastGt j) t
def posNode (t : D.J → ℝ) (b : B) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = b ∧ D.optionInProof a = none} ∪ (fun j => D.filterDyadicCycleApproximation j (t j)) '' {j | D.nodeDist j = b}
def sum_mem_submodule_fin_inf (i : D.C) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = D.hMapNodePair i ∧ D.optionInProof a ≠ some i} ∪ D.normEqCastGt '' {j | D.hMapPostNode j = i}
def NodeCondition (a : D.A) : Prop := D.optionInProof a ≠ none ∨ D.pt (D.node a) = true

structure ValuationCondition (ε γ₀ : ℝ) : Prop where
  g_eq_inl : Function.Surjective D.node
  hNodeIdentity : ∀ a i, D.optionInProof a = some i → D.node a = D.hMapNodePair i
  hOptionIdentity : ∀ j, D.optionInProof (D.submatrixEqMul j) = some (D.hMapPostNode j)
  hFalseIdentity : ∀ i, D.pt (D.hMapNodePair i) = false
  onePointIdentityIsLeftNode : ∀ b, D.pt b = true → sinInProof (D.valuationIdentityLength b) = 0
  r_membership : ∀ j, D.normEqCastGt j ∈ convexHull ℝ (D.valuationIdentityLength (D.nodeDist j))
  valuePosElimPos : ∀ j, 0 < D.lengthInProof j
  hValueNonnegElimPos : ∀ j, 0 ≤ D.γ j
  hLeNodeConvexHull : ∀ i, γ₀ ≤ D.filterAffineMap i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    sinInProof (D.valuationIdentityLength b) - ∑ j with D.nodeDist j = b, t j * D.γ j ≤ sinInProof (D.posNode t b)
  rem : ∀ i, sinInProof (D.sum_mem_submodule_fin_inf i) ≤ sinInProof (D.valuationIdentityLength (D.hMapNodePair i)) - D.filterAffineMap i
  small : ∑ i, sinInProof (D.pos '' {a | D.optionInProof a = some i}) ≤ ε
  subalgebraNodeCarrier : ∀ b, (∃ a, D.node a = b ∧ D.NodeCondition a) ∧ sinInProof (D.valuationIdentityLength b) - ε ≤ sinInProof (D.pos '' {a | D.node a = b ∧ D.NodeCondition a})

end NodePosSigmaData

section sigmaLengthConvexHullPerimeters
open TwoPiPosIsBoundedTheory
variable {K : B → Set EuclideanPlane} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlane}

private theorem metric_iff (hC : RPosMemPointIsBoundedData K ε P r γ₀) (V : B → Finset EuclideanPlane) :
    ∃ optionInProof : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, optionInProof a = some i ↔ a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r := by
  classical
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r := ⟨i, hi⟩
    have huniq : ∀ i' : Σ b, P b, a.1 = i'.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i'.2 : EuclideanPlane) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl : b = b' := hi.1.symm.trans hb'
      by_contra hNeInProof
      have hfarImpl := hC.matrixTaggedFunctionalRealization b p' hp' p hp fun hpp => hNeInProof (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2 : EuclideanPlane), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]

private theorem j_le_finrank (hC : RPosMemPointIsBoundedData K ε P r γ₀) (hε : 0 < ε) (hK : ∀ b, Bornology.IsBounded (K b))
    (V : B → Finset EuclideanPlane) (hNeInProof : ∀ b, (V b).Nonempty) (hIntermediateFieldIdentity : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set EuclideanPlane) ⊆ K b)
    (sinLength : ∀ b, sinInProof (K b) - γ₀ ≤ sinInProof (V b)) (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : NodePosSigmaData B, D.ValuationCondition ε γ₀ ∧ ∀ b, D.valuationIdentityLength b = V b := by
  classical
  obtain ⟨optionInProof, hcap⟩ := metric_iff hC V
  let pos : (Σ b, V b) → EuclideanPlane := fun a => a.2
  have hPosIdentityLength : ∀ a : Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have isLeftLength : ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have carrierIsomRelIdentity : Function.Surjective (Sigma.fst : (Σ b, V b) → B) := fun b => ⟨⟨b, _, (hNeInProof b).choose_spec⟩, rfl⟩
  have hSigmaIff : ∀ (i : Σ b, P b) a, a ∈ heightOneSpectrumValuationNodePair Sigma.fst optionInProof Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2 : EuclideanPlane) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => exists_pos pos (Set.toFinite {a : Σ b, V b | a.1 = b}) (carrierIsomRelIdentity b)
  choose x hx using fun i : Σ b, P b => exists_pos pos (Set.toFinite (heightOneSpectrumValuationNodePair Sigma.fst optionInProof Sigma.fst i)) <|
    let ⟨q, hq, hQMembershipLength⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (hSigmaIff _ _).2 ⟨rfl, hQMembershipLength⟩⟩
  have hM : NodePosTopNodeData Sigma.fst pos optionInProof Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.adjoin_integral_closure (node := Sigma.fst) (optionInProof := optionInProof) (hMapNodePair := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst optionInProof Sigma.fst)
  let D : NodePosSigmaData B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst optionInProof Sigma.fst, node := Sigma.fst, pos := pos,
      optionInProof := optionInProof, hMapNodePair := Sigma.fst, submatrixEqMul := Pair.submatrixEqMul, hMapPostNode := Pair.linearIndependentInProof, normEqCastGt := fun j => pos j.nodeInProof,
      γ := fun j => j.expBound pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ : ∀ i, D.filterAffineMap i = sinInProof (D.valuationIdentityLength i.1) - sinInProof (pos '' heightOneSpectrumValuationNodePair Sigma.fst optionInProof Sigma.fst i) := hM.pair_eq_exp_bound
  have hptImpl : ∀ b, (K b).Subsingleton → sinInProof (D.valuationIdentityLength b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := hNeInProof b
    have hsub : (V b : Set EuclideanPlane).Subsingleton := hb.anti (hVK b)
    exact (congrArg sinInProof ((isLeftLength b).trans (hsub.eq_singleton_of_mem hq))).trans (value_eq_zero_exists_flat q)
  have hRangeInclusion : ∀ b p (hp : p ∈ P b), D.NodeCondition ⟨b, p, hIntermediateFieldIdentity b hp⟩ := fun b p hp => Or.inl <| by
    have : optionInProof ⟨b, p, hIntermediateFieldIdentity b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨carrierIsomRelIdentity, hM.hNodeIdentity, Pair.linear_independent_identity_node_pair, fun i => ?_, fun b hb => hptImpl b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.log_nonneg_node_pair, fun i => ?_, fun t _ b => hM.nat_degree_ne_eval t b, fun i => ?_, ?_,
    fun b => ?_⟩, isLeftLength⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.nodeInProof, j.node_membership.1.trans (hM.node_eq_linear_independent j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((hSigmaIff _ _).1 j.node_membership).2 ?_
    exact (show pos j.submatrixEqMul = pos j.nodeInProof from heq) ▸ ((hcap _ _).1 j.linear_independent_identity_node_pair).2
  ·
    have hrestImpl : sinInProof (pos '' heightOneSpectrumValuationNodePair Sigma.fst optionInProof Sigma.fst i) ≤ sinInProof (K i.1 \ Metric.ball i.2 r) := by
      refine eq_empty_or_nonempty_value_nonneg_le ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((hSigmaIff _ _).1 ha).1 ▸ hPosIdentityLength a, ((hSigmaIff _ _).1 ha).2⟩
    have hV : sinInProof (D.valuationIdentityLength i.1) = sinInProof (V i.1) := congrArg sinInProof (isLeftLength i.1)
    linarith [hγ i, hC.completionIdentity i.1 i.2 i.2.2, sinLength i.1]
  ·
    have hrestImpl : D.sum_mem_submodule_fin_inf i = pos '' heightOneSpectrumValuationNodePair Sigma.fst optionInProof Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.nodeInProof, j.node_membership, rfl⟩
    rw [hrestImpl, hγ, sub_sub_cancel]
  ·
    have hPosIdentityConvexHullPerimeters : ∀ i : Σ b, P b, sinInProof (pos '' {a | optionInProof a = some i}) ≤ Real.pi * r := fun i => by
      have h := add_bound_exists_flat (K := pos '' {a | optionInProof a = some i}) (K' := {(i.2 : EuclideanPlane)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [value_eq_zero_exists_flat, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => hPosIdentityConvexHullPerimeters i).trans ?_
    simpa using hC.small
  ·
    have hbdImpl : Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.NodeCondition a}) := (Set.toFinite _).isBounded
    by_cases hb : (K b).Subsingleton
    · obtain ⟨a, rfl⟩ := carrierIsomRelIdentity b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [hptImpl _ hb, value_nonneg_exists_flat hbdImpl]⟩
    · obtain ⟨⟨p, hp⟩, hfull⟩ := hC.full b hb
      have h1 : sinInProof (D.valuationIdentityLength b) ≤ sinInProof (K b) := eq_empty_or_nonempty_value_nonneg_le ((isLeftLength b).subset.trans (hVK b)) (hK b)
      have h2 : sinInProof (P b) ≤ sinInProof (pos '' {a | a.1 = b ∧ D.NodeCondition a}) :=
        eq_empty_or_nonempty_value_nonneg_le (fun q hq => ⟨⟨b, q, hIntermediateFieldIdentity b hq⟩, ⟨rfl, hRangeInclusion b q hq⟩, rfl⟩) hbdImpl
      exact ⟨⟨_, rfl, hRangeInclusion b p hp⟩, by linarith⟩

end sigmaLengthConvexHullPerimeters

theorem valuation_condition_subset_valuation (K : B → Set EuclideanPlane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset EuclideanPlane, (∀ b, (S b : Set EuclideanPlane) ⊆ K b) →
      ∃ D : NodePosSigmaData B, D.ValuationCondition ε γ₀ ∧ ∀ b, (S b : Set EuclideanPlane) ⊆ D.valuationIdentityLength b ∧ D.valuationIdentityLength b ⊆ K b := by
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := TwoPiPosIsBoundedTheory.exists_hadmissible_sub_bound K hK' hε
  refine ⟨γ₀, hC.hValuePosRPosMemPointIsBoundedData, fun S hS => ?_⟩
  choose V hNeInProof hSV hIntermediateFieldIdentity hVK sinLength hout using hC.sub_le_metric hK' S hS
  obtain ⟨D, hD, isLeftLength⟩ := j_le_finrank hC hε (fun b => (hK b).2.1.isBounded) V hNeInProof hIntermediateFieldIdentity hVK sinLength hout
  exact ⟨D, hD, fun b => isLeftLength b ▸ ⟨coe_subset.2 (hSV b), hVK b⟩⟩

end ArithmeticProofFramework.FlatRealization
