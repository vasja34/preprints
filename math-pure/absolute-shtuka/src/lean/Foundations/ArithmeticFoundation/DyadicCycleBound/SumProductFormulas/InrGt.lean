-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.MatrixSubmoduleValuationSubring
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.TermLift

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

theorem good_gt_inr_gt {𝓛 : MatrixSubmoduleSrcData} {x c : ℕ} (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleConditionCenterInvariant c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6Impl : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.MatrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x)
    (h8Impl : x ≤ 2 ^ 𝓛.T) : @StarCastGtCondition Val.aevalEqZeroSValid _ _ _ (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x)
      (y : BinaryVector 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.Cc ⊕ 𝓛.MatrixSubmodule × Fin 𝓛.b ⊕ Fin 𝓛.SubmoduleMatrixCondition → F) =>
      adjoinEqTop (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.card_bound_card_condition fun g k => y g (.inl k)).valuationBoundCharTwoMid c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.card_bound_card_condition fun g k => y g (.inl k)).centerInvariant (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          adjoinEqTop ((P.card_bound_card_condition fun g k => y g (.inl k)).matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none)) :=
  good_gt hψ hn hb h5 h6Impl h7 h8Impl

theorem inr_gt_sum_product_formulas [V : Val] {𝓛 : MatrixSubmoduleSrcData} {x c s α : ℕ} (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleConditionCenterInvariant c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.MatrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x) (h8Impl : x ≤ 2 ^ 𝓛.T)
    (submoduleValFrameCellsData : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant ⊕ Bool × 𝓛.SubalgebraValuationSubring → F) → SubmoduleAddMonoidAlgebraFrame) (hB : ∀ c, ArgCondition s α (submoduleValFrameCellsData c)) :
    StarCastGtCondition (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.MatrixSubmodule + (𝓛.l + 2) * card 𝓛.MatrixSubmoduleSumProductFormulas))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) =>
      P.natDegreeIdentity (fun a => 𝓛.submoduleCenterInvariant y (a.1, .inr a.2)) (fun c z a b => submoduleValFrameCellsData c (algebraicIndependentAlgebraic z a b)) (𝓛.mulMemOfReal 0 y) (𝓛.mulMemOfReal 1 y) := by
  have valuationBoundCharTwoMid : AtTopCondition.ValGoodCondition 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    @StarCastGtCondition.mono Val.aevalEqZeroSValid _ _ _ _ _ _ _ _ _ (good_gt_inr_gt hψ hn hb h5 h6Impl h7 h8Impl) le_rfl le_rfl fun P y =>
      propext_exacts_eq (and_congr_right' (AtTopCondition.submodule_card_iff_inl (y := fun g k => y g (.inr k))).symm)
  exact (AtTopCondition.submodule_gt_term_lift valuationBoundCharTwoMid hn hb hB).mono (AtTopCondition.card_le_pow h5 h6Impl h7) (AtTopCondition.pow_bound_in_proof_term_lift h5 h7) fun _ _ => rfl

end
end ArithmeticProofFramework.DyadicCycleBound
