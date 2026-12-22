-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.TagCondition

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem tendsto_bound_flat_evaluations (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : CardMonoCondition (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), TagMatrixIccData r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (adjoinIdentity 1 (fun k => (hend (n j) j (b k).c).up (-(b k).h))
          (fun i => (hend (n j) j (a i).c).up (a i).h) m).ex F 1) elimDistinct
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (elimDistinct : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hElimDistinctEqMonoLeft : TendstoIdealMembershipCondition (elimDistinct : Filter ℕ) (PropDecidableFlatTheory.logCardTagCondition n e) := fun ξ => (PropDecidableFlatTheory.at_top_log_card n e ξ).mono_left hhy
  have pairElimPos := fun ξ ζ => (PropDecidableFlatTheory.tendsto_gt_log_card F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := exists_data_at_to_nn_real F elimDistinct one_pos (PropDecidableFlatTheory.logCardTagCondition n e) (PropDecidableFlatTheory.logCardTagCondition n e) hElimDistinctEqMonoLeft hElimDistinctEqMonoLeft
    fun ξ ζ => ⟨_, (pairElimPos ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ finiteIndexInProof β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.ack_membership F ξ ζ) (pairElimPos ξ ζ)⟩,
    fun b a m hb ha => PropDecidableFlatTheory.tendsto_gt_tag F he hn hhy hr b a m hb ha⟩
  · refine PropDecidableFlatTheory.pow_bound_in_proof_tag_condition F n e hr m hθ (fun _ => PropDecidableFlatTheory.tag_in_proof_tag_condition θ _) ?_
    rintro (_ | i)
    exacts [rfl, PropDecidableFlatTheory.tag_in_proof_tag_condition θ _]
  · refine PropDecidableFlatTheory.pow_bound_in_proof_tag_condition F n e hr m hθ ?_ fun _ => PropDecidableFlatTheory.tag_in_proof_tag_condition θ _
    rintro (_ | k)
    exacts [rfl, PropDecidableFlatTheory.tag_in_proof_tag_condition θ _]

end ArithmeticProofFramework.FlatRealization
