-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.OwnBoth
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Deduction
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.SubmoduleMembership
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.RoleTag

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

open LevelReduction

def LabSubmoduleCondition (P : FrameFrameNormData) (k σ₁ nR : ℕ) (minAnalyticAt sz : Bool → ℕ) {X submoduleValuationCondition : Type} [Fintype X] [Fintype submoduleValuationCondition] (E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame)
    (f : (X → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → SubmoduleAddMonoidAlgebraFrame), DepSubmoduleSubgroupEquivDepData P k f lab V ∧
    card R ≤ nR ∧ ∀ factorialBound, ∃ recInl : ((R ⊕ X) ⊕ Fin (minAnalyticAt factorialBound) × submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame, SubmoduleValCondition (sz factorialBound) recInl ∧ (∀ x, SignTypeExactsCondition (recInl x)) ∧
      ∀ κ, factorialBound = true ∨ ValuationCondition σ₁ lab κ → ∀ x,
        V κ x = ∑ w, recInl (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem linear_independent_gt_sign_type {P : FrameFrameNormData} {k σ₁ nR tNotMem G q₀ u l Λ : ℕ} {linearIndependentInProof : Bool → ℕ} {X submoduleSlotsIdle Ls submoduleMatchingTransfer : Type} [Fintype X] [Fintype submoduleSlotsIdle]
    [Fintype Ls] [Fintype submoduleMatchingTransfer] (e : X ≃ submoduleSlotsIdle × BinaryVector l) {E : (Ls ⊕ submoduleMatchingTransfer × BinaryVector l → F) → SubmoduleAddMonoidAlgebraFrame} {f : (X → F) → SubmoduleAddMonoidAlgebraFrame}
    (h : LowOrbitRangeActionData P k σ₁ nR tNotMem G q₀ u linearIndependentInProof E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (linearIndependentInProof b * (u + card (Ls ⊕ submoduleMatchingTransfer × BinaryVector l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    LabSubmoduleCondition P k σ₁ nR linearIndependentInProof (fun b => 2 * linearIndependentInProof b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (linearIndependentInProof b * card (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, submoduleMatrixSubmoduleSubmoduleCondition, _, _, lab, V, argFrameLeCoreCondition, hR, hExpIdentityFrameLeCoreCondition, H⟩ := h
  have hX : card X = card (submoduleSlotsIdle × BinaryVector l) := Fintype.card_congr e
  let ε : (X → F) ≃ (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, lab, fun κ x => V κ (ε x), ?_, hR, fun factorialBound => ?_⟩
  · simpa [ε] using argFrameLeCoreCondition.isomorphic_impl_isomorphic ε
  have h1 := h1 factorialBound
  rw [mul_add (linearIndependentInProof factorialBound)] at h1
  have hAddLeL : card submoduleSlotsIdle ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨algebraMapInProof, h0⟩ := value_eq_zero_power_estimates (A := submoduleSlotsIdle) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨padicIntDistinct, h0Impl⟩ := value_eq_zero_power_estimates (A := submoduleMatrixSubmoduleSubmoduleCondition) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨leCiSupBddAboveRangeLe, tg, hF, -, epSignType⟩ := H factorialBound (Fin (linearIndependentInProof factorialBound)) (Fin Λ) (Fin Λ) algebraMapInProof padicIntDistinct (linearIndependentInProof factorialBound * u) (q₀ + 3 * Λ) Λ h0 h0Impl
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := GetRightGetLeftTheory.card_bound_deduction_sum_product_formulas (submoduleSlotsIdle := submoduleSlotsIdle) (matrixSubmoduleCenterInvariant := Fin (linearIndependentInProof factorialBound)) (Ls := Ls) (submoduleMatchingTransfer := submoduleMatchingTransfer) (l := l)
  have hDistEqHcover := GetRightGetLeftTheory.inl_gt e h0 h0Impl hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at hDistEqHcover
  refine ⟨_, @submodule_in_proof_arg_comp .aevalEqZeroSValid _ _ _ _ hDistEqHcover ?_, fun _ => SignTypeExactsCondition.adjoin_eq_top _, fun κ hκ x => GetRightGetLeftTheory.sum_identity_deduction (epSignType κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem submodule_frame_sum_product_formulas [Val] {P : FrameFrameNormData} {k σ₁ nR T submoduleMatrixIdentity x : ℕ} {minAnalyticAt sz : Bool → ℕ} {X submoduleValuationCondition Q : Type} [Fintype X] [Fintype submoduleValuationCondition]
    [Fintype Q] {E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} {f : (X → F) → SubmoduleAddMonoidAlgebraFrame} (h : LabSubmoduleCondition P k σ₁ nR minAnalyticAt sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (submoduleMatrixIdentity * 2 ^ T))
    (h3 : (card Q + submoduleMatrixIdentity + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    SubmoduleOwnBoth P.frameInProof P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + minAnalyticAt false * card submoduleValuationCondition + nR + (k + 1) * T) +
            submoduleMatrixIdentity * (sz true + minAnalyticAt true * card submoduleValuationCondition + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + minAnalyticAt false * card submoduleValuationCondition + 3 * T) + submoduleMatrixIdentity * (nR + card X + minAnalyticAt true * card submoduleValuationCondition + 3 * T)⟩
      (submodulePrImpl (T := T) (J := Q) f) (both (submoduleBoth (J := Q ⊕ Fin submoduleMatrixIdentity) (submoduleSubmonoidEnd := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (submodulePrImpl (J := Q × Fin (minAnalyticAt false) ⊕ Fin submoduleMatrixIdentity × Fin (minAnalyticAt true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  submodule_frame_submodule_membership hV hR H h0 hT h1 h2 h3 h4 h5

def signTypeSumProductFormulas (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (normedFieldEqNorm v : ℤ) - 2 ^ d)

theorem submodule_frame_sign_type [V : Val] {frameInProof : Frame} {T i c h D₁ m d k W : ℕ} {J submoduleValuationCondition : Type} [Fintype J] [Fintype submoduleValuationCondition] {E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame}
    (hE : ∀ x, idealEqLog D₁ (E x) ≤ 2 ^ m ∧ CoeffSupportCondition 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ frameInProof.D)
    (hV : ∀ j ≤ i, V.SrcCompatAevalIffTgtData j (signTypeSumProductFormulas d)) (h3 : card submoduleValuationCondition + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : frameInProof.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + frameInProof.s ≤ h) :
    SubmoduleOwnBoth frameInProof i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (submodulePrImpl (T := T) (J := J) E)
      (submoduleBoxEmpty (Q := Fin W) (J := Fin (2 ^ (2 * k))) (submoduleSubmonoidEnd := Fin (k - 2)) (Kv := Fin 2)) :=
  SignTypeExtendApplyTheory.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end ArithmeticProofFramework.DyadicCycleBound
