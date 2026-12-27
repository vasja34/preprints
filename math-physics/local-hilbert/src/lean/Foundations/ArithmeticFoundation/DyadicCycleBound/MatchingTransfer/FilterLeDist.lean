-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.InlInr

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J submoduleSubmonoidEnd : Type} [Fintype J] [Fintype submoduleSubmonoidEnd]

lemma card_eq_add_filter_le_dist : card (IntermediateFieldFinInf x) = 2 * (x + 2) := by simp
lemma card_eq_add_matching_transfer : card (IntermediateFieldMatrix x) = 3 * x + 7 := by simp; omega
lemma card_le_add_filter_le_dist (h : 3 * x + 7 ≤ w) : card (MatrixMatchingTransfer x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma card_le_pow_filter_le_dist_card : card (SubmoduleElimComp x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma card_le_add_matching_transfer (hN : card J ≤ N) : card (DualNumber J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma card_le_pow_filter_le_dist_matching_transfer (hN : card J ≤ N) : card (IntermediateFieldFinInf x × J × InlTransfer (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (InlTransfer (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, card_eq_add_filter_le_dist]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma card_le_pow_card (hN : card J ≤ N) : card (IdealInlInr J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := card_le_pow_filter_le_dist_matching_transfer (x := x) hN
  have : card (Option (DEqAdd x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma add_le_pow_filter_le_dist : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma card_le_pow_matching_transfer (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (SubmoduleMatrixInlInr J x w) + card (SubmoduleMatrixMatchingTransfer J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((card_le_add_filter_le_dist h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 add_le_pow_filter_le_dist)))
    (card_le_pow_filter_le_dist_card (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((card_le_add_matching_transfer (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 add_le_pow_filter_le_dist)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (card_le_pow_filter_le_dist_matching_transfer (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := IntermediateFieldFinInf x × _), Fintype.card_prod J, Fintype.card_sum (α := MatrixMatchingTransfer x w),
    Fintype.card_prod Bool (DualNumber J x), Fintype.card_prod (IntermediateFieldFinInf x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma card_le_pow_filter_le_dist (hN : card J ≤ N) (hT : card submoduleSubmonoidEnd ≤ τ) : card (MatrixCenterInvariant J submoduleSubmonoidEnd x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ submoduleSubmonoidEnd) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (add_le_pow_filter_le_dist (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (IntermediateFieldMatrix x) ≤ 4 * (x + 2) ^ 2 by
    have := add_le_pow_filter_le_dist (x := x); rw [card_eq_add_matching_transfer]; omega)) t
  have a3 := Nat.mul_le_mul (card_le_pow_filter_le_dist_matching_transfer (x := x) hN) t
  have a4Impl := Nat.mul_le_mul ((card_le_add_matching_transfer (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 add_le_pow_filter_le_dist))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := IntermediateFieldFinInf x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (IntermediateFieldMatrix x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma card_le_pow (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × DualNumber J x) + (card (Bool × DualNumber J x) +
    (card J * (200 * (s + x * w + card (MatrixMatchingTransfer x w) + card (SubmoduleElimComp x w))) + card (IntermediateFieldFinInf x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := add_le_pow_filter_le_dist (x := x)
  have a1 : s + x * w + card (MatrixMatchingTransfer x w) + card (SubmoduleElimComp x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := card_le_add_filter_le_dist h; have := card_le_pow_filter_le_dist_card (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((card_le_add_matching_transfer (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, card_eq_add_filter_le_dist]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma filter_le_dist_matching_transfer (hN : card J ≤ N) : card J * (2 * s) + card (IntermediateFieldFinInf x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (IntermediateFieldFinInf x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := add_le_pow_filter_le_dist (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [card_eq_add_filter_le_dist]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
