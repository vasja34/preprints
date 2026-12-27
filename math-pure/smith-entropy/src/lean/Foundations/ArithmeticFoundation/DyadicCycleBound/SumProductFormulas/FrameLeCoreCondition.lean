-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.UniformMordellCountSharpEqRoot

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

theorem frame_le_core_condition {𝓛 : MatrixSubmoduleSrcData} {P : FrameFrameNormData} {k nR tNotMem G q₀ u x : ℕ} {linearIndependentInProof : Bool → ℕ} {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame}
    {f : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame} (h : LowOrbitRangeActionData P k P.σ nR tNotMem G q₀ u linearIndependentInProof E
      fun w : 𝓛.ValuationSubringInProof × BinaryVector 𝓛.T' → SubmoduleIdealMvPowerSeries (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : linearIndependentInProof false ≤ card 𝓛.MatrixSubmoduleCenterInvariant) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : tNotMem ≤ G * (𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.submoduleMatchingTransfer ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData + (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleMatchingTransfer) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h8Impl : x ≤ 2 ^ 𝓛.T) :
    ∃ PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x, ∀ L : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame, (∀ y, CoeffSupportCondition 0 P.i₀ (L y)) → ∑ y, idealEqLog P.frameInProof.D (L y) ≤ 2 ^ P.c →
      CoreCondition (2 * k / 2 ^ P.frameInProof.s) (comapBoundZeroLeOneLe P.frameInProof.H P.i₀ (∑ y, L y * f y))
        (comapBoundZeroLeOneLe P.frameInProof.H (P.i₀ + k) (∑ y, L y * ∑ κ, adjoinEqTop (PrImpl.good κ) * (PrImpl.card_bound_card_condition κ).val E (𝓛.submoduleCenterInvariant y))) := by
  obtain ⟨R, submoduleMatrixSubmoduleSubmoduleCondition, _, _, lab, V, argFrameLeCoreCondition, hR, hExpIdentityFrameLeCoreCondition, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleMatchingTransfer) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := LocPosCondition.add_le_card hA
  obtain ⟨hLogBoundFrameLeCoreCondition, hN, hq2Impl, hk⟩ := LocPosCondition.pow_bound_in_proof_uniform_mordell_count_sharp_eq_root hA1 (by omega) (h7.trans h8Impl)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨padicIntDistinct, c0, c1⟩ := LocPosCondition.exists_submodule_subgroup (submoduleMatrixSubmoduleSubmoduleCondition := submoduleMatrixSubmoduleSubmoduleCondition) (subgroupInProof := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨leCiSupBddAboveRangeLe, tg, hF, hc, hw⟩ := hS false 𝓛.MatrixSubmoduleCenterInvariant _ _ (LocPosCondition.submoduleControl (LocPosCondition.valuationSubringSubalgebraUniformMordellCountSharpEqRoot 𝓛)) padicIntDistinct (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (LocPosCondition.submodule_eq_zero_control _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ BinaryVector 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let TwoFamGenSymData := fun κ : BinaryVector 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ LevelReduction.ValuationCondition P.σ lab fun r => κ (e r)
  obtain ⟨card_bound_card_condition, p1, p2⟩ := LocPosCondition.card_bound_eq_elim (TwoFamGenSymData := TwoFamGenSymData) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.support_eq_algebra_map e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV hLogBoundFrameLeCoreCondition
    (by rw [Fintype.card_fin]; omega) h4
  have toXInProof : card (BinaryVector 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have p3Impl := p2.eval_distinct_elim (SubmoduleCard.algeb_identity e (w := 2 * 𝓛.T + 1) P.σ argFrameLeCoreCondition.1 (by rw [toXInProof, pow_succ]; omega))
  refine ⟨⟨fun κ => TwoFamGenSymData fun p => κ p.1 p.2, fun κ => card_bound_card_condition fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    p3Impl.le ?_ fun _ => rfl⟩, fun L l1 l2_impl => ?_⟩
  · refine (LocPosCondition.pow_bound_in_proof_loc_pos_condition (by omega) (by omega) ?_ (hV.card_le_mul_sum_product_formulas (by omega))).trans hx
    rw [toXInProof, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert LocPosCondition.valuation_condition_identity argFrameLeCoreCondition hQ e L l1 l2_impl using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = adjoinEqTop (TwoFamGenSymData κ) * (card_bound_card_condition κ).val E _
    by_cases g : TwoFamGenSymData κ
    · rw [(p1 κ g).2]
    · rw [value_eq_zero_convex_hull_perimeters g, zero_mul, zero_mul]

end
end ArithmeticProofFramework.DyadicCycleBound
