-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ExistenceOfValuations

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

theorem exists_val_frame : ∃ l, 1 ≤ l ∧ ∀ [Val] {frameInProof : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : AddBoxData} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    HFCondition frameInProof T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ ValuationCondition : (BinaryVector T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → ValuationCondition S) ∧
      Box frameInProof h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : BinaryVector T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          adjoinEqTop (ValuationCondition fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * submoduleSparseCompaction y := by
  obtain ⟨l₀, inrComapEqValuation⟩ := exists_card_valuation_condition_existence_of_valuations
  refine ⟨l₀ + 1, by omega, fun {_ frameInProof T h i W W' N j k τ τ' w p} Q J _ _ hQ hJImpl hN hW hWT hj hT hτ hk hτ' hc pb => ?_⟩
  have hl : l₀ ≤ l₀ + 1 := by omega
  have analyticAtInProof : 0 < l₀ + 1 := by omega
  generalize l₀ + 1 = l at *
  obtain ⟨Q', J', _, _, ValuationCondition, a1, a2, a3, a4Impl⟩ := inrComapEqValuation T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (hJImpl.trans_eq (mul_assoc ..)) (by rw [pow_add]; omega) hW hWT hj
    (hT.trans (Nat.mul_le_mul (by omega) (by simp; omega)))
  have integralIdentity : l₀ * 8 ^ j * W * (64 * N) ≤ l * 8 ^ j * 64 * (W * N) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (8 ^ j * 64 * (W * N)) hl) |>.trans_eq (by ring)
  refine ⟨ValuationCondition, a3, Box.use (a4Impl.mono (Nat.mul_le_mul integralIdentity (by simp; omega)) le_rfl
    (Nat.mul_le_mul integralIdentity (by simp; omega))) (pb Q' J' _ _ ?_ ?_ (by simpa using hτ') (by simp))⟩
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
    calc _ = 64 * l * (j + 1) * (2 ^ j * card Q') := by ring
      _ ≤ 64 * l * (j + 1) * (l * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ (a2.trans (by gcongr))
      _ = _ := by ring
  · rw [mul_assoc _ 64]
    exact a1.trans (by gcongr)

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
