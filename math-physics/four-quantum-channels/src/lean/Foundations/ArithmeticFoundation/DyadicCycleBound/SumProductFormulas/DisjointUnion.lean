-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.GetLeftBind

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)

noncomputable section

namespace LocPosCondition
variable {𝓛 : MatrixSubmoduleSrcData} {N q s : ℕ}

def CardSubmoduleCondition (𝓛 : MatrixSubmoduleSrcData) (N : ℕ) : Prop :=
  card 𝓛.MatrixSubmoduleCenterInvariant * (card 𝓛.Ls + card 𝓛.submoduleMatchingTransfer) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData + 1) ≤ N

namespace CardSubmoduleCondition
variable (h : CardSubmoduleCondition 𝓛 N)
include h
lemma card_le_n : card (𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) + card (ElimInrConditionGetLeftBind 𝓛) ≤ N := by
  have e : card (ElimInrConditionGetLeftBind 𝓛) = 2 ^ 𝓛.T * 𝓛.SubmoduleMatrixCondition := by simp
  rw [Fintype.card_prod, e]
  simp only [CardSubmoduleCondition, mul_add] at h
  omega
lemma card_le_mul : card 𝓛.MatrixCenterInvariant + 1 ≤ 2 * N := by
  have e : card 𝓛.MatrixCenterInvariant = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.SubmoduleMatrixCondition) + 2 ^ 𝓛.T * 𝓛.matrixValFrameCellsData := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [CardSubmoduleCondition, mul_add, mul_one] at h
  omega
lemma card_le_n_disjoint_union : card 𝓛.MatrixSubmoduleCenterInvariant * card 𝓛.Ls ≤ N := by simp only [CardSubmoduleCondition, mul_add] at h; omega
lemma exists_matrix_diagonal : 2 ^ 𝓛.T ≤ N := by simp only [CardSubmoduleCondition, mul_add] at h; omega

variable {subgroupInProof : Type} [Fintype subgroupInProof]
lemma card_le_mul_disjoint_union (h3 : card subgroupInProof + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.MatrixSubmoduleCenterInvariant * card (𝓛.Ls ⊕ 𝓛.submoduleMatchingTransfer × ((Bool ⊕ 𝓛.SubmoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.SubmoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.MatrixSubmoduleCenterInvariant * (card 𝓛.Ls + card 𝓛.submoduleMatchingTransfer) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.submoduleMatchingTransfer]
  calc _ ≤ card 𝓛.MatrixSubmoduleCenterInvariant * (card 𝓛.Ls * q + card 𝓛.submoduleMatchingTransfer * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.MatrixSubmoduleCenterInvariant * (card 𝓛.Ls + card 𝓛.submoduleMatchingTransfer) * q := by ring
    _ ≤ _ := by gcongr
lemma card_le_mul_card (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) × Option 𝓛.SubmoduleSubmonoidEnd) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.card_le_n) (by simp; omega)
lemma frame_pre (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.MatrixCenterInvariant × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.card_le_mul) (by simpa)
lemma maximal_ideal_eq_log (h3 : card subgroupInProof + 1 ≤ q) : card (Fin (card (ElimInrConditionGetLeftBind 𝓛)) × Option subgroupInProof) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.card_le_n) (by simpa)
lemma card_le_mul_sum_product_formulas (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (BinaryVector 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleMatchingTransfer × Option 𝓛.SubmoduleSubmonoidEnd) ⊕
      (𝓛.MatrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixValFrameCellsData) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (BinaryVector 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleMatchingTransfer × Option 𝓛.SubmoduleSubmonoidEnd) ⊕
      (𝓛.MatrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixValFrameCellsData) × Option (Fin 𝓛.b))) = card 𝓛.MatrixSubmoduleCenterInvariant * card 𝓛.Ls +
      card ((𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) × Option 𝓛.SubmoduleSubmonoidEnd) + card (𝓛.MatrixCenterInvariant × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.card_le_n_disjoint_union
  have := h.exists_matrix_diagonal
  have := h.card_le_mul_card (q := q) (by omega)
  have := h.frame_pre (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma disjoint_union_impl (h3 : card subgroupInProof + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.MatrixSubmoduleCenterInvariant × (𝓛.Ls ⊕ 𝓛.submoduleMatchingTransfer × ((Bool ⊕ 𝓛.SubmoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (ElimInrConditionGetLeftBind 𝓛)) × Option subgroupInProof) ⊕
      (𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) × Option 𝓛.SubmoduleSubmonoidEnd) ⊕ 𝓛.MatrixCenterInvariant × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (BinaryVector 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleMatchingTransfer × Option 𝓛.SubmoduleSubmonoidEnd) ⊕
        (𝓛.MatrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixValFrameCellsData) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.card_le_mul_disjoint_union (subgroupInProof := subgroupInProof) (q := q) (by omega)
  have := h.card_le_mul_card (q := q) (by omega)
  have := h.frame_pre (q := q) (by omega)
  have := h.maximal_ideal_eq_log (subgroupInProof := subgroupInProof) (q := q) (by omega)
  have := h.card_le_mul_sum_product_formulas (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.exists_matrix_diagonal
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.MatrixSubmoduleCenterInvariant, mul_assoc 3]
  omega
end CardSubmoduleCondition

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound
