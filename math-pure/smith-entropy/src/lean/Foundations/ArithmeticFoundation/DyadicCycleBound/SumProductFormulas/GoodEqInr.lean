-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ShapeKindDataTags

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

theorem good_eq_inr {𝓛 : MatrixSubmoduleSrcData} {x : ℕ} (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (hψ : 𝓛.InjectiveInlCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame)
    (w : BinaryVector 𝓛.T × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData) → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) :
    ∑ κ, adjoinEqTop (P.good κ) * (P.card_bound_card_condition κ).val E w =
      P.natDegreeIdentity (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.oneLeValuation (submodulePrImpl E) z * adjoinEqTop (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [GoodCardBoundSubmoduleSrcData.natDegreeIdentity, aevalNeIdeal, @elim_gt_sum_product_formulas Val.aevalEqZeroSValid]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← ShapeKindData.submodule_gt_elim_shape_kind_data_tags (P.ok κ h) (ShapeKindData.center_invariant_ne_none_iff_exists (P.ok κ h) hψ hb) E κ, one_identity_equivalence_loc h, one_mul]
    simp only [Sum.elim_inl, one_identity_equivalence_loc h, one_mul]
  · simp only [Sum.elim_inl, value_eq_zero_convex_hull_perimeters h, zero_mul, sum_const_zero]

end
end ArithmeticProofFramework.DyadicCycleBound
