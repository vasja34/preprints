-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.GoodEqInr
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.FrameLeCoreCondition
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.InrGt
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.SubalgebraGt
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.OwnBoth
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ValuationFilterCondition
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Submodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

structure ValFrameCellsData (𝓛 : MatrixSubmoduleSrcData) (V : Val) (frameInProof : Frame) (p : AddBoxData)
    (y k₀ k₁ r h h₀ x actionValFrameCellsData c₁ c m toSubmoduleValFrameCellsData g m₁ m₃ b w modularFormEta : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.ep_impl
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : frameInProof.H 0 = h
  H1 : frameInProof.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : frameInProof.H (r - 1) = h
  Hw : ∀ j, frameInProof.H j < 2 ^ w
  ok : V.SubringLamCondition frameInProof.D 0 r
  b1_impl : card V.matrixSumProductFormulas * 2 ^ V.a ≤ 2 ^ b
  b2_impl : 2 * frameInProof.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  power_series : 10 ^ 8 ≤ 𝓛.T
  traceEnd : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (actionValFrameCellsData + 1) * (card 𝓛.MatrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x
  x2_impl : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.SubalgebraValuationSubring
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.SubalgebraValuationSubring) +
    10 ^ 4 * 2 ^ 𝓛.l * ((actionValFrameCellsData + 𝓛.l + 𝓛.H + 2) * card 𝓛.MatrixSubmodule + (𝓛.l + 2) * card 𝓛.MatrixSubmoduleSumProductFormulas) ≤ modularFormEta
  w1Impl : (10 ^ 5 * (modularFormEta + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + frameInProof.D < 2 ^ w
  inlGt : 10 ^ 7 * (10 ^ 5 * (modularFormEta + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.ValuationSubringInProof + 𝓛.T) ≤ y
  hPowLeMatrix : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.matrixValFrameCellsData
  c1 : h / frameInProof.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.MatrixSubmoduleSumProductFormulas * 2 ^ (𝓛.l + 1) + card 𝓛.MatrixSubmodule * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  hCardBoundValFrameCellsData : card 𝓛.TwoNegCondition * (card 𝓛.submoduleMatchingTransfer * 2 ^ (𝓛.l + 1) + toSubmoduleValFrameCellsData) * 2 ^ 𝓛.T + m₃ ≤ m₁
  hAddLeC : (𝓛.H + 3) * (g + m₁) ≤ c
  hFrameBoundValFrameCellsData : (m + p.cm) * 2 ^ 𝓛.T + h / frameInProof.D + 1 ≤ m₃
  hFrameLeH : (𝓛.H + 4) * (g + m₃) + frameInProof.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.MatrixSubmodule * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ frameInProof.s
  mvPolynomialIteFalseRify : 4 * r * (2 * (frameInProof.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.MatrixSubmoduleSumProductFormulas * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.MatrixSubmodule * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ frameInProof.Δ

section
open PrimeCharPConditionValFrameCellsData
variable {𝓛 : MatrixSubmoduleSrcData} {V : Val} {frameInProof : Frame} {p : AddBoxData} {y k₀ k₁ r h h₀ x actionValFrameCellsData c₁ c m toSubmoduleValFrameCellsData g m₁ m₃ b w modularFormEta : ℕ}
  (n : ValFrameCellsData 𝓛 V frameInProof p y k₀ k₁ r h h₀ x actionValFrameCellsData c₁ c m toSubmoduleValFrameCellsData g m₁ m₃ b w modularFormEta)
include n

private lemma ValFrameCellsData.val_eq_submodule (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleConditionCenterInvariant actionValFrameCellsData)
    {submoduleValFrameCellsData : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant ⊕ Bool × 𝓛.SubalgebraValuationSubring → F) → SubmoduleAddMonoidAlgebraFrame}
    (hB : ∀ j, ArgCondition (p.s + card 𝓛.SubalgebraValuationSubring) p.α (submoduleValFrameCellsData j)) :
    ∃ U : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame, @SubalgebraVal Val.aevalEqZeroSValid _ _ y U ∧ ∀ PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x, ∃ δ : MatrixValuationFilterCondition 𝓛, ∀ xl ofRealMulVec,
      comapBoundZeroLeOneLe frameInProof.H 1 (rangeIdentitySumProductFormulas h * U (valuationSubringValuationFilterCondition δ xl ofRealMulVec)) = adjoinEqTop (xl = ofRealMulVec) / 2 +
        comapBoundZeroLeOneLe frameInProof.H r (rangeIdentitySumProductFormulas h * PrImpl.natDegreeIdentity (uniformMordellCountSharpEqRoot δ) (fun j z a b => submoduleValFrameCellsData j (algebraicIndependentAlgebraic z a b)) xl ofRealMulVec) := by
  have hCellsIdentity := (inr_gt_sum_product_formulas hψ hn n.cells n.power_series n.traceEnd n.x1 n.x2_impl submoduleValFrameCellsData hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, hvalImpl⟩ := val_eq_finsupp (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.w1Impl
    (by have := n.b2_impl; omega) (val_subalgebra_gt n.ok n.b1_impl n.b2_impl hCellsIdentity)
  obtain ⟨U, hU, hδ⟩ := integral_bound_valuation_filter_condition (h₀ := h₀) (y := y) hΨ n.hPowLeMatrix (by
    have h1 := n.inlGt
    have h2 := n.power_series
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun PrImpl => (hδ PrImpl).imp fun δ H xl ofRealMulVec => ?_⟩
  have h0 := finsupp_eq_pow_add_monoid_algebra_sign_type (H := frameInProof.H) (by rw [n.H0, n.hh]; omega)
  have h1 := hvalImpl PrImpl (valuationSubringValuationFilterCondition δ xl ofRealMulVec)
  simp only [submodule_identity_valuation_filter_condition, valuation_subring_identity_valuation_filter_condition, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, rangeIdentitySumProductFormulas, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = ofRealMulVec
  · simp [q]; field_simp
  · simp [q]

private lemma ValFrameCellsData.split {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} (hψ : 𝓛.InjectiveInlCondition) {U : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame} {PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x}
    (H : ∀ L : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame, (∀ z, CoeffSupportCondition 0 1 (L z)) → ∑ z, idealEqLog frameInProof.D (L z) ≤ 2 ^ c₁ →
      CoreCondition (2 * k₀ / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H 1 (∑ z, L z * U z))
        (comapBoundZeroLeOneLe frameInProof.H (1 + k₀) (∑ z, L z * ∑ κ, adjoinEqTop (PrImpl.good κ) * (PrImpl.card_bound_card_condition κ).val E (𝓛.submoduleCenterInvariant z))))
    (δ : MatrixValuationFilterCondition 𝓛) (xl ofRealMulVec : 𝓛.SubringMvPolynomial) :
    CoreCondition (2 * k₀ / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H 1 (rangeIdentitySumProductFormulas h * U (valuationSubringValuationFilterCondition δ xl ofRealMulVec))) (comapBoundZeroLeOneLe frameInProof.H (1 + k₀)
      (rangeIdentitySumProductFormulas h * PrImpl.natDegreeIdentity (uniformMordellCountSharpEqRoot δ) (fun _ z a b => 𝓛.oneLeValuation (submodulePrImpl E) z * adjoinEqTop (a = b)) xl ofRealMulVec)) := by
  have h1 := H (fun z => adjoinEqTop (z = valuationSubringValuationFilterCondition δ xl ofRealMulVec) * rangeIdentitySumProductFormulas h) (fun z => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (range_identity_sum_product_formulas h)) (by
    rw [Fintype.sum_eq_single (valuationSubringValuationFilterCondition δ xl ofRealMulVec) fun z hz => by simp [hz]]
    simpa using pow_bound_in_proof_range_identity (range_identity_le_pow frameInProof.valuePosValFrameCellsData h) n.c1)
  simp only [mul_assoc, sum_identity_bool] at h1
  have hl := valuation_subring_identity_valuation_filter_condition δ xl ofRealMulVec 0
  have hr := valuation_subring_identity_valuation_filter_condition δ xl ofRealMulVec 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [good_eq_inr PrImpl hψ n.cells, submodule_identity_valuation_filter_condition] at h1
  change CoreCondition _ _ (comapBoundZeroLeOneLe _ _ (_ * PrImpl.natDegreeIdentity _ _ (𝓛.mulMemOfReal 0 _) (𝓛.mulMemOfReal 1 _))) at h1
  rwa [hl, hr] at h1
end

open PrimeCharPConditionValFrameCellsData in
theorem mid_cells {𝓛 : MatrixSubmoduleSrcData} {V : Val} {frameInProof : Frame} {p : AddBoxData} {y k₀ k₁ r h h₀ x actionValFrameCellsData c₁ c m toSubmoduleValFrameCellsData g m₁ m₃ b w modularFormEta : ℕ}
    (n : ValFrameCellsData 𝓛 V frameInProof p y k₀ k₁ r h h₀ x actionValFrameCellsData c₁ c m toSubmoduleValFrameCellsData g m₁ m₃ b w modularFormEta) {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} (hψ : 𝓛.InjectiveInlCondition)
    (hn : 𝓛.MatrixSubmoduleSubmoduleConditionCenterInvariant actionValFrameCellsData) (hE : ∀ z, idealEqLog frameInProof.D (E z) ≤ 2 ^ toSubmoduleValFrameCellsData ∧ CoeffSupportCondition 0 (1 + k₀) (E z))
    (dualNumberDualNumberFilterCondition : ∀ f : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame, @SubalgebraVal Val.aevalEqZeroSValid _ _ y f →
      ∃ PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x, ∀ L : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame, (∀ z, CoeffSupportCondition 0 1 (L z)) → ∑ z, idealEqLog frameInProof.D (L z) ≤ 2 ^ c₁ →
        CoreCondition (2 * k₀ / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H 1 (∑ z, L z * f z))
          (comapBoundZeroLeOneLe frameInProof.H (1 + k₀) (∑ z, L z * ∑ κ, adjoinEqTop (PrImpl.good κ) * (PrImpl.card_bound_card_condition κ).val E (𝓛.submoduleCenterInvariant z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      MidSubmonoidEndCondition frameInProof 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid hIsWeightedHomogeneousGtOne hmid shiftValFrameCellsData using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose submoduleValFrameCellsData hB hNatDegreeLeNValFrameCellsData submoduleChoose using fun j : Fin (𝓛.H + 1) =>
    (shiftValFrameCellsData j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.ep_impl) (by omega) (by have := hj j p.ep_impl; omega)).mv_polynomial_identity_sign_type_acc 𝓛.SubalgebraValuationSubring n.faces
  obtain ⟨U, hU, hδ⟩ := n.val_eq_submodule hψ hn hB
  obtain ⟨PrImpl, primeValFrameCellsData⟩ := dualNumberDualNumberFilterCondition U hU
  obtain ⟨δ, hδ⟩ := hδ PrImpl
  have g1 := n.g1
  have hCardBoundValFrameCellsData := n.hCardBoundValFrameCellsData
  have hFrameBoundValFrameCellsData := n.hFrameBoundValFrameCellsData
  have hFrameLeH := n.hFrameLeH
  rw [add_mul] at g1 hFrameBoundValFrameCellsData
  have hPowEqLeOfAddLeLeft : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left hFrameBoundValFrameCellsData)
  have hΓ : card 𝓛.SubalgebraCenterInvariant ≤ 2 ^ g := card_identity_submodule.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.SubringMvPolynomial ≤ 2 ^ g := card_identity_sum_product_formulas.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + frameInProof.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at hFrameLeH; omega
  have hFrameIdentityValFrameCellsData : ∀ j z (a b : BinaryVector 𝓛.T → 𝓛.SubalgebraValuationSubring → F), idealEqLog frameInProof.D (mid j z * adjoinEqTop (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    mul_le_pow_range_identity (pow_bound_in_proof_range_identity (hmid j z).1 (by omega)) (SignTypeExactsCondition.adjoin_eq_top _)
  have hMidIdentityValFrameCellsData : ∀ j z (a b : BinaryVector 𝓛.T → 𝓛.SubalgebraValuationSubring → F), CoeffSupportCondition 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * adjoinEqTop (a = b)) :=
    fun j z a b => (hmid j z).2.mul (SignTypeExactsCondition.adjoin_eq_top _).ep_impl
  have hFrameGtIdentity := frame_gt_submodule PrImpl (uniformMordellCountSharpEqRoot δ) h (r := r) (fun j => frame_gt_mul (hIsWeightedHomogeneousGtOne j)) (by omega) (by omega)
    (fun j z a b => (submodule_in_proof_sum_product_formulas (fun z => (hE z).2) z).mul (SignTypeExactsCondition.adjoin_eq_top _).ep_impl) hMidIdentityValFrameCellsData
    (fun j z a b => mul_le_pow_range_identity (pow_bound_in_proof_range_identity (submodule_le_card_submodule (fun z => (hE z).1) z) (by omega)) (SignTypeExactsCondition.adjoin_eq_top _))
    (fun j z a b => pow_bound_in_proof_range_identity (hFrameIdentityValFrameCellsData j z a b) (by omega)) (by omega) hΓ hS n.hAddLeC
  have pure := core_condition_frame PrImpl (uniformMordellCountSharpEqRoot δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (hMidIdentityValFrameCellsData j z a b).mono le_rfl (by have := hj j k₁; omega)) hFrameIdentityValFrameCellsData (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have hFrameGtIdentityValFrameCellsData := frame_gt_submodule PrImpl (uniformMordellCountSharpEqRoot δ) h (r := r) (fun j => submoduleChoose j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (hMidIdentityValFrameCellsData j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (hNatDegreeLeNValFrameCellsData j _).2) hFrameIdentityValFrameCellsData
    (fun j z a b => pow_bound_in_proof_range_identity (hNatDegreeLeNValFrameCellsData j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at hFrameGtIdentityValFrameCellsData
  obtain ⟨A, hA, ha, hc⟩ := rank_le_core_condition (r := r) (fun xl ofRealMulVec => hδ xl ofRealMulVec ▸ n.split hψ primeValFrameCellsData δ xl ofRealMulVec) hFrameGtIdentity pure hFrameGtIdentityValFrameCellsData
    (by omega)
  refine acc_acc (R := 4 * r * (2 * (frameInProof.D * h) + 1) ^ r * card 𝓛.SubalgebraCenterInvariant) card_identity_sum_product_formulas A (hA.trans ?_) ha hc n.acc
    (card_identity_submodule (𝓛 := 𝓛) ▸ n.mvPolynomialIteFalseRify)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.ep_impl : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end ArithmeticProofFramework.DyadicCycleBound
