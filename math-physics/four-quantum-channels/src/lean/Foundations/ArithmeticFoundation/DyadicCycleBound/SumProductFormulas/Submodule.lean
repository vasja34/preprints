-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.RangeIdentity
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PrimeCharPConditionValFrameCellsData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : MatrixSubmoduleSrcData}

lemma card_identity_sum_product_formulas : card 𝓛.SubringMvPolynomial = 2 ^ (card 𝓛.MatrixSubmodule * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma card_identity_submodule : card 𝓛.SubalgebraCenterInvariant = 2 ^ ((𝓛.k₀ + card 𝓛.MatrixSubmoduleSumProductFormulas * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma submodule_le_card_submodule {D toSubmoduleValFrameCellsData : ℕ} {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} (hE : ∀ z, idealEqLog D (E z) ≤ 2 ^ toSubmoduleValFrameCellsData) (x : BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant → F) :
    idealEqLog D (𝓛.oneLeValuation (submodulePrImpl E) x) ≤ 2 ^ (card 𝓛.TwoNegCondition * (card 𝓛.submoduleMatchingTransfer * 2 ^ (𝓛.l + 1) + toSubmoduleValFrameCellsData) * 2 ^ 𝓛.T) := by
  have hc : card (BinaryVector 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer) × BinaryVector (𝓛.l + 1) → F) ≤
      2 ^ (card 𝓛.TwoNegCondition * card 𝓛.submoduleMatchingTransfer * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T) := by simp [pow_mul]
  refine pow_bound_in_proof_range_identity (sum_le_pow_range_identity hc fun sl => mul_le_pow_index (a := 0) (pow_bound_in_proof_of_real_mul_vec (SignTypeExactsCondition.adjoin_eq_top _))
    (mul_le_pow_index (a := 0) (pow_bound_in_proof_of_real_mul_vec (SignTypeExactsCondition.adjoin_eq_top _))
      (prod_le_card_range_identity fun g => prod_le_card_range_identity fun j => hE _))) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  ring

lemma submodule_in_proof_sum_product_formulas {i : ℕ} {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} (hE : ∀ z, CoeffSupportCondition 0 i (E z)) (x : BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant → F) :
    CoeffSupportCondition 0 i (𝓛.oneLeValuation (submodulePrImpl E) x) :=
  CoeffSupportCondition.mpr_in_proof fun _ _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul ((SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun _ _ => CoeffSupportCondition.inl_mem_inr fun _ _ => hE _))

abbrev TopIntSmulSubData (𝓛 : MatrixSubmoduleSrcData) :=
  Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant → F) → (BinaryVector 𝓛.T → 𝓛.SubalgebraValuationSubring → F) → (BinaryVector 𝓛.T → 𝓛.SubalgebraValuationSubring → F) → SubmoduleAddMonoidAlgebraFrame

variable {x : ℕ} (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (w : BinaryVector 𝓛.T × Fin 𝓛.matrixValFrameCellsData → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) (h : ℕ)

def submoduleSubringMvPolynomial (γ : 𝓛.SubalgebraCenterInvariant) (x s : 𝓛.SubringMvPolynomial) : SubmoduleAddMonoidAlgebraFrame := rangeIdentitySumProductFormulas h * (adjoinEqTop (P.good fun g k => γ g (.inl k)) *
  ((P.card_bound_card_condition fun g k => γ g (.inl k)).submoduleZMod γ w * (P.card_bound_card_condition fun g k => γ g (.inl k)).submoduleSumProductFormulas 0 γ x s))
def submoduleAevalNeIdeal (γ : 𝓛.SubalgebraCenterInvariant) (x s : 𝓛.SubringMvPolynomial) : SubmoduleAddMonoidAlgebraFrame := (P.card_bound_card_condition fun g k => γ g (.inl k)).submoduleSumProductFormulas 1 γ x s

lemma range_identity_eq_submodule (subalgebraMatrix : TopIntSmulSubData 𝓛) (xl ofRealMulVec : 𝓛.SubringMvPolynomial) : rangeIdentitySumProductFormulas h * P.natDegreeIdentity w subalgebraMatrix xl ofRealMulVec =
    aevalNeIdeal 𝓛.toFunSuccAbove (submoduleSubringMvPolynomial P w h) (submoduleAevalNeIdeal P) (fun c z => subalgebraMatrix c ((P.card_bound_card_condition fun g k => z.1 g (.inl k)).comapIffValuation c z)) xl ofRealMulVec :=
  subalgebra_matrix_identity ..

lemma submodule_in_proof_sign_type_exacts_condition (γ : 𝓛.SubalgebraCenterInvariant) (x s : 𝓛.SubringMvPolynomial) : SignTypeExactsCondition (submoduleAevalNeIdeal P γ x s) := SignTypeExactsCondition.adjoin_eq_top _

lemma submodule_in_proof_subring_mv_polynomial {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.SubalgebraCenterInvariant) (x s : 𝓛.SubringMvPolynomial) : CoeffSupportCondition 0 i (submoduleSubringMvPolynomial P w h γ x s) :=
  ((range_identity_sum_product_formulas h).mono le_rfl hi).mul ((SignTypeExactsCondition.adjoin_eq_top _).mul ((SignTypeExactsCondition.adjoin_eq_top _).mul (SignTypeExactsCondition.adjoin_eq_top _))).ep_impl

lemma submodule_le_pow_submodule {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.SubalgebraCenterInvariant) (x s : 𝓛.SubringMvPolynomial) :
    idealEqLog D (submoduleSubringMvPolynomial P w h γ x s) ≤ 2 ^ m :=
  mul_le_pow_range_identity (pow_bound_in_proof_range_identity (range_identity_le_pow hD h) hm) ((SignTypeExactsCondition.adjoin_eq_top _).mul ((SignTypeExactsCondition.adjoin_eq_top _).mul (SignTypeExactsCondition.adjoin_eq_top _)))

variable {frameInProof : Frame} {i k c m g r : ℕ} {subalgebraMatrix submoduleSubalgebraMatrixNormFlags : TopIntSmulSubData 𝓛}

lemma frame_gt_submodule (H : ∀ j, SubmoduleSpanConditionNormFlags frameInProof h (i + j.1 * k) k c (subalgebraMatrix j) (submoduleSubalgebraMatrixNormFlags j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b)) (e' : ∀ j z a b, CoeffSupportCondition 0 (i + j.1 * k + k) (submoduleSubalgebraMatrixNormFlags j z a b))
    (n : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, idealEqLog frameInProof.D (submoduleSubalgebraMatrixNormFlags j z a b) ≤ 2 ^ m)
    (hm : h / frameInProof.D + 1 ≤ m) (hΓ : card 𝓛.SubalgebraCenterInvariant ≤ 2 ^ g) (hS : card 𝓛.SubringMvPolynomial ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    CondSuccCondition frameInProof.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (frameInProof.ρ h r * card 𝓛.SubalgebraCenterInvariant * card 𝓛.SubringMvPolynomial / 2 ^ frameInProof.Δ))
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (rangeIdentitySumProductFormulas h * P.natDegreeIdentity w subalgebraMatrix xl ofRealMulVec))
      fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + (𝓛.H + 1) * k) (rangeIdentitySumProductFormulas h * P.natDegreeIdentity w submoduleSubalgebraMatrixNormFlags xl ofRealMulVec) := by
  simp only [range_identity_eq_submodule]
  obtain ⟨TrdegOverCondition, d1, d2⟩ := frame_gt_sum_product_formulas 𝓛.toFunSuccAbove (submoduleSubringMvPolynomial P w h) (submoduleAevalNeIdeal P) _ _
    (fun j => frame_gt_range_identity (H j) fun z : 𝓛.SubalgebraCenterInvariant × 𝓛.SubalgebraMatrixSubmodule × 𝓛.SubalgebraMatrixSubmodule => (P.card_bound_card_condition fun g k => z.1 g (.inl k)).comapIffValuation j z)
    (submodule_in_proof_subring_mv_polynomial P w h hi) (fun _ _ _ => (submodule_in_proof_sign_type_exacts_condition ..).ep_impl) (fun _ _ _ _ => e _ _ _ _)
    (fun _ _ _ _ => (e' _ _ _ _).mono le_rfl (le_of_eq (by ring))) (submodule_le_pow_submodule P w h frameInProof.valuePosValFrameCellsData hm)
    (fun _ _ _ => pow_bound_in_proof_of_real_mul_vec (submodule_in_proof_sign_type_exacts_condition ..)) (fun _ _ _ _ => n _ _ _ _) (fun _ _ _ _ => n' _ _ _ _) hΓ hS hc
  refine ⟨TrdegOverCondition, d1.trans ?_, d2⟩
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, Nat.cast_mul]
  gcongr
  exact matrix_z_mod_bound frameInProof h hr

lemma core_condition_frame (hi : 1 ≤ i) (e : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b)) (n : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m)
    (hm : h / frameInProof.D + 1 ≤ m) (hΓ : card 𝓛.SubalgebraCenterInvariant ≤ 2 ^ g) (hS : card 𝓛.SubringMvPolynomial ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + frameInProof.s ≤ frameInProof.H i) (xl ofRealMulVec : 𝓛.SubringMvPolynomial) :
    CoreCondition (1 / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H i (rangeIdentitySumProductFormulas h * P.natDegreeIdentity w subalgebraMatrix xl ofRealMulVec))
      (comapBoundZeroLeOneLe frameInProof.H (i + 1) (rangeIdentitySumProductFormulas h * P.natDegreeIdentity w subalgebraMatrix xl ofRealMulVec)) := by
  rw [range_identity_eq_submodule]
  exact trunc ((subalgebra_matrix_range_identity _ (submodule_in_proof_subring_mv_polynomial P w h hi) (fun _ _ _ => (submodule_in_proof_sign_type_exacts_condition ..).ep_impl) (fun _ _ _ _ => e _ _ _ _)
    xl ofRealMulVec).mono le_rfl i.le_succ) (subalgebra_matrix_le_pow _ (submodule_le_pow_submodule P w h frameInProof.valuePosValFrameCellsData hm)
    (fun _ _ _ => pow_bound_in_proof_of_real_mul_vec (submodule_in_proof_sign_type_exacts_condition ..)) (fun _ _ _ _ => n _ _ _ _) hΓ hS xl ofRealMulVec) hc

end
end ArithmeticProofFramework.DyadicCycleBound.PrimeCharPConditionValFrameCellsData
