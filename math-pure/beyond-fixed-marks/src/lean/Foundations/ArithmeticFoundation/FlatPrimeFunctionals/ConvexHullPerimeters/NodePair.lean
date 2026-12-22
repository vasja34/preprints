-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.SubBound

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TwoPiPosIsBoundedTheory
variable {A B C : Type}

structure PosMemMaxNodeData (pos : A → EuclideanPlane) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, cosSin θ (pos a) ≤ cosSin θ (pos (s θ))
  measurableGtENNReal : ∀ a, MeasurableSet {θ | s θ = a}

theorem exists_pos (pos : A → EuclideanPlane) {T : Set A} (hT : T.Finite) (hNeInProof : T.Nonempty) :
    ∃ s, PosMemMaxNodeData pos T s := by
  classical
  let _ : MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h : ∃ s : ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, cosSin θ (pos a) ≤ cosSin θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne' : T.Nonempty := hNeInProof
  clear hNeInProof
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have hsetImpl : MeasurableSet {θ | ∀ a' ∈ T, cosSin θ (pos a') ≤ cosSin θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (SinCosTheory.continuous_gt_cos_sin _) (SinCosTheory.continuous_gt_cos_sin _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, cosSin θ (pos a') ≤ cosSin θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite hsetImpl measurable_const hmeas⟩
    · beta_reduce
      split_ifs
      · exact mem_cons_self a T
      · exact mem_cons_of_mem (hmem θ)
    · beta_reduce
      split_ifs with hc
      · exact (mem_cons.1 ha').elim (fun h => h ▸ le_rfl) (hc a')
      · push Not at hc
        obtain ⟨a'', ha'', hlt⟩ := hc
        exact (mem_cons.1 ha').elim (fun h => h ▸ hlt.le.trans (hmax θ a'' ha'')) (hmax θ a')

theorem PosMemMaxNodeData.pos_eq_cos_sin {pos : A → EuclideanPlane} {T : Set A} {s : ℝ → A} (h : PosMemMaxNodeData pos T s) (hT : T.Finite) (θ : ℝ) :
    value_eq_zero_range (pos '' T) θ = cosSin θ (pos (s θ)) :=
  le_antisymm (SinCosTheory.c_bound_range_eq_max ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (SinCosTheory.cos_sin_bound (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

variable (node : A → B) (pos : A → EuclideanPlane) (optionInProof : A → Option C) (hMapNodePair : C → B)

def heightOneSpectrumValuationNodePair (i : C) : Set A := {a | node a = hMapNodePair i ∧ optionInProof a ≠ some i}

def Pair : Type := {j : C × A × A // optionInProof j.2.1 = some j.1 ∧ j.2.2 ∈ heightOneSpectrumValuationNodePair node optionInProof hMapNodePair j.1}

variable {node optionInProof hMapNodePair}

namespace Pair
variable (j : Pair node optionInProof hMapNodePair)

def linearIndependentInProof : C := j.1.1
def submatrixEqMul : A := j.1.2.1
def nodeInProof : A := j.1.2.2

theorem linear_independent_identity_node_pair : optionInProof j.submatrixEqMul = some j.linearIndependentInProof := j.2.1
theorem node_membership : j.nodeInProof ∈ heightOneSpectrumValuationNodePair node optionInProof hMapNodePair j.linearIndependentInProof := j.2.2

theorem ext' {j j' : Pair node optionInProof hMapNodePair} (hk : j.submatrixEqMul = j'.submatrixEqMul) (hx : j.linearIndependentInProof = j'.linearIndependentInProof → j.nodeInProof = j'.nodeInProof) : j = j' := by
  have hc : j.linearIndependentInProof = j'.linearIndependentInProof := Option.some.inj (j.linear_independent_identity_node_pair.symm.trans (hk ▸ j'.linear_independent_identity_node_pair))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))

theorem adjoin_integral_closure [Finite A] [Finite C] : Finite (Pair node optionInProof hMapNodePair) := Subtype.finite

variable (k : B → ℝ → A) (x : C → ℝ → A)

def nodeLinearIndependent : Set ℝ := {θ | k (node j.submatrixEqMul) θ = j.submatrixEqMul ∧ x j.linearIndependentInProof θ = j.nodeInProof}

def charpolyIdentity : ℝ → ℝ := (j.nodeLinearIndependent k x).indicator fun θ => cosSin θ (pos j.submatrixEqMul) - cosSin θ (pos j.nodeInProof)

def expBound : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.charpolyIdentity pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure NodePosTopNodeData (node : A → B) (pos : A → EuclideanPlane) (optionInProof : A → Option C) (hMapNodePair : C → B) (k : B → ℝ → A)
    (x : C → ℝ → A) : Prop where
  hNodeIdentity : ∀ a i, optionInProof a = some i → node a = hMapNodePair i
  top : ∀ b, PosMemMaxNodeData pos {a | node a = b} (k b)
  out : ∀ i, PosMemMaxNodeData pos (heightOneSpectrumValuationNodePair node optionInProof hMapNodePair i) (x i)

namespace NodePosTopNodeData
variable (h : NodePosTopNodeData node pos optionInProof hMapNodePair k x)
include h

theorem node_eq_linear_independent (j : Pair node optionInProof hMapNodePair) : node j.submatrixEqMul = hMapNodePair j.linearIndependentInProof := h.hNodeIdentity _ _ j.linear_independent_identity_node_pair

theorem charpoly_identity_nonneg (j : Pair node optionInProof hMapNodePair) (θ : ℝ) : 0 ≤ j.charpolyIdentity pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.submatrixEqMul)).max θ j.nodeInProof (j.node_membership.1.trans (h.node_eq_linear_independent j).symm)
  rwa [hθ.1] at this

theorem interval_integrable_charpoly_identity (j : Pair node optionInProof hMapNodePair) :
    IntervalIntegrable (j.charpolyIdentity pos k x) volume 0 (2 * Real.pi) := by
  have hm : MeasurableSet (j.nodeLinearIndependent k x) := ((h.top _).measurableGtENNReal _).inter ((h.out _).measurableGtENNReal _)
  have hi : IntervalIntegrable (fun θ => cosSin θ (pos j.submatrixEqMul) - cosSin θ (pos j.nodeInProof)) volume 0 (2 * Real.pi) :=
    ((SinCosTheory.continuous_gt_cos_sin _).fun_sub (SinCosTheory.continuous_gt_cos_sin _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩

theorem log_nonneg_node_pair (j : Pair node optionInProof hMapNodePair) : 0 ≤ j.expBound pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.charpoly_identity_nonneg j θ) zero_le_two

def pairNode {b : B} {θ : ℝ} {i : C} (hi : optionInProof (k b θ) = some i) : Pair node optionInProof hMapNodePair :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem pair_node_eq_cos_sin {b : B} {θ : ℝ} {i : C} (hi : optionInProof (k b θ) = some i) :
    (h.pairNode hi).charpolyIdentity pos k x θ = cosSin θ (pos (k b θ)) - cosSin θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.pairNode hi).nodeLinearIndependent k x) ⟨congrArg (k · θ) hb, rfl⟩ _

theorem charpoly_identity_eq_zero {b : B} {θ : ℝ} {j : Pair node optionInProof hMapNodePair} (hb : node j.submatrixEqMul = b)
    (hj : ∀ hi : optionInProof (k b θ) = some j.linearIndependentInProof, j ≠ h.pairNode hi) : j.charpolyIdentity pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk : k b θ = j.submatrixEqMul := hb ▸ hθ.1
  exact hj (hk ▸ j.linear_independent_identity_node_pair) (Pair.ext' hk.symm fun _ => hθ.2.symm)

variable [Finite A] [Fintype (Pair node optionInProof hMapNodePair)]

private theorem pair_eq_charpoly_identity [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node optionInProof hMapNodePair with j.linearIndependentInProof = i, j.charpolyIdentity pos k x θ =
      value_eq_zero_range (pos '' {a | node a = hMapNodePair i}) θ - value_eq_zero_range (pos '' heightOneSpectrumValuationNodePair node optionInProof hMapNodePair i) θ := by
  rw [(h.top _).pos_eq_cos_sin (Set.toFinite _), (h.out _).pos_eq_cos_sin (Set.toFinite _)]
  by_cases hi : optionInProof (k (hMapNodePair i) θ) = some i
  · have hcap : (h.pairNode hi).linearIndependentInProof = i := rfl
    rw [sum_eq_single_of_mem (h.pairNode hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.pair_node_eq_cos_sin]
    intro j hj hNeInProof
    obtain rfl := (mem_filter.1 hj).2
    exact h.charpoly_identity_eq_zero (h.node_eq_linear_independent j) fun _ => hNeInProof
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.charpoly_identity_eq_zero (h.node_eq_linear_independent j) fun hi' => absurd hi' hi

theorem pair_eq_exp_bound [DecidableEq C] (i : C) :
    ∑ j : Pair node optionInProof hMapNodePair with j.linearIndependentInProof = i, j.expBound pos k x =
    sinInProof (pos '' {a | node a = hMapNodePair i}) - sinInProof (pos '' heightOneSpectrumValuationNodePair node optionInProof hMapNodePair i) := by
  have hc : ∀ T : Set A, IntervalIntegrable (value_eq_zero_range (pos '' T)) volume 0 (2 * Real.pi) := fun T =>
    (continuous_in_proof_range_eq_max ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.expBound, sinInProof]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.interval_integrable_charpoly_identity j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.pair_eq_charpoly_identity]

abbrev posNode (pos : A → EuclideanPlane) (t : Pair node optionInProof hMapNodePair → ℝ) (b : B) : Set EuclideanPlane :=
  pos '' {a | node a = b ∧ optionInProof a = none} ∪
    (fun j => AffineMap.lineMap (pos j.submatrixEqMul) (pos j.nodeInProof) (t j)) '' {j : Pair node optionInProof hMapNodePair | node j.submatrixEqMul = b}

private theorem pos_eq_pair [DecidableEq B] (t : Pair node optionInProof hMapNodePair → ℝ) (b : B) (θ : ℝ) :
    value_eq_zero_range (pos '' {a | node a = b}) θ - ∑ j with node (Pair.submatrixEqMul j) = b, t j * Pair.charpolyIdentity pos j k x θ ≤
      value_eq_zero_range (posNode pos t b) θ := by
  have hbdImpl : IsBounded (posNode pos t b) := (Set.toFinite _).isBounded
  have hb : node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).pos_eq_cos_sin (Set.toFinite _)]
  rcases hi : optionInProof (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact SinCosTheory.cos_sin_bound hbdImpl (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.charpoly_identity_eq_zero (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.pairNode hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.pair_node_eq_cos_sin]
    · refine le_trans (le_of_eq ?_) (SinCosTheory.cos_sin_bound hbdImpl (Or.inr ⟨h.pairNode hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, SinCosTheory.cos_sin_identity_convex_hull_perimeters, SinCosTheory.cos_sin_identity_hv_impl, SinCosTheory.cos_sin_identity]
      change _ = _ * (cosSin θ (pos (x i θ)) - cosSin θ (pos (k b θ))) + cosSin θ (pos (k b θ))
      ring
    · intro j hj hNeInProof
      rw [h.charpoly_identity_eq_zero (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl : i = j.linearIndependentInProof := Option.some.inj (hi.symm.trans hi')
      exact hNeInProof

theorem nat_degree_ne_eval [DecidableEq B] (t : Pair node optionInProof hMapNodePair → ℝ) (b : B) :
    sinInProof (pos '' {a | node a = b}) - ∑ j with node (Pair.submatrixEqMul j) = b, t j * Pair.expBound pos j k x ≤
      sinInProof (posNode pos t b) := by
  have hvImpl : IntervalIntegrable (value_eq_zero_range (pos '' {a | node a = b})) volume 0 (2 * Real.pi) :=
    (continuous_in_proof_range_eq_max (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs : IntervalIntegrable (value_eq_zero_range (posNode pos t b)) volume 0 (2 * Real.pi) :=
    (continuous_in_proof_range_eq_max (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd : ∀ j ∈ univ.filter fun j => node (Pair.submatrixEqMul j) = b,
      IntervalIntegrable (fun θ => t j * Pair.charpolyIdentity pos j k x θ) volume 0 (2 * Real.pi) :=
    fun j _ => (h.interval_integrable_charpoly_identity j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hvImpl.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.pos_eq_pair t b θ
  rw [intervalIntegral.integral_sub hvImpl hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.expBound, sinInProof, ← mul_div_assoc, ← sum_div]
  linarith

end NodePosTopNodeData

end ArithmeticProofFramework.FlatRealization.TwoPiPosIsBoundedTheory
