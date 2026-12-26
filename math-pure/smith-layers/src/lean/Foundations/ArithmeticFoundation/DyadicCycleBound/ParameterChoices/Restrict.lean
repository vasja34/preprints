-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.CardMatrixCondition
public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ExistenceOfValuations
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.BoxFrame
import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.ExistsValFrame

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

def insInProof (x C K v w : ℕ) : AddBoxData := ⟨3, C * K * v * logLeNatAbs w, C * K * v * logLeNatAbs w, 0, x * v⟩

def ValFrameConditionRestrict (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (frameInProof : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : AddBoxData), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    HFCondition frameInProof T h (i + 3) p W' (c₂ * N) (τ + C) w → HFCondition frameInProof T h i (insInProof x C K (W * N * w) w + p) W N τ (x * w)

private lemma add_identity_restrict (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem restrict_impl_restrict (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ ValFrameConditionRestrict x c c₂ C := by
  obtain ⟨l, analyticAtInProof, inrComapEqValuation⟩ := MatrixTranslateIsSymmPhaseCases.exists_val_frame
  obtain ⟨x, j, hj, hx⟩ := MatrixTranslateIsSymmPhaseCases.pow_bound_in_proof_box_frame e l
  obtain ⟨C₁, tr⟩ := @transfer Val.aevalEqZeroSValid (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @exists_val Val.aevalEqZeroSValid x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, c3Impl⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V frameInProof T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, hasImpl, e1, e2, e3Impl, e4⟩ i W W' N k τ w p
    i0 i1_impl hN hk hw minAnalyticAt hNormIdentityRestrict hW hWDvdN hPointSubmoduleBound hvImpl hc pb Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hAevalGtRestrict hKEqPeriodPair
  have hECImpl : E ≤ C := by omega
  have padicValNatRestrict : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ hECImpl).trans hw
  have w1Impl : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at padicValNatRestrict; omega
  have w2_impl : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have submoduleMatrix : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at hPointSubmoduleBound; omega
  have smoothCurveRestrict : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have hWT : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ submoduleMatrix).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hWDvdN)
  have evalEvalRestrict : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hWT)
  have hNt : C ≤ 2 ^ T * W * N :=
    smoothCurveRestrict.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ submoduleMatrix))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ hvImpl).trans_eq (by ring)
  have ws : w ≤ K * w * logLeNatAbs w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold logLeNatAbs; positivity))
  have dist_bound_mul_mem_of_real := fun i' x' a b c => hφ V frameInProof.D i' w x' (hasImpl i' a b) e4 minAnalyticAt hNormIdentityRestrict c
  have HI := ins V frameInProof.D i _ w _ (MatrixTranslateIsSymmPhaseCases.submodule_pow_le_pow_right (elim_in_proof_equality_gadgets (dist_bound_mul_mem_of_real i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V frameInProof.D (i + 1) _ x' w _ a (elim_in_proof_val_elim (dist_bound_mul_mem_of_real (i + 1) x' (by omega) (by omega) a) a ws)
  have completionIdentityGt := MatrixTranslateIsSymmPhaseCases.one_le_pow_le_trans (K := K) (by omega) (show 1 ≤ w by omega) hNt
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 e3Impl
  have step := MatrixTranslateIsSymmPhaseCases.exists_card_valuation_condition HI (hF.intermediate_field_gt i0 (by omega) i1_impl) Q J submoduleSubmonoidEnd hQ hJImpl hN hAevalGtRestrict hk (by omega) (by omega) padicValNatRestrict
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hECImpl) hWDvdN)
    (MatrixTranslateIsSymmPhaseCases.le_trans_add_le_add_left completionIdentityGt (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hECImpl)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => inrComapEqValuation Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) hWT (by omega) hPointSubmoduleBound w1Impl w2_impl (by omega) hc pb
  obtain ⟨b1_impl, b2_impl⟩ := MatrixTranslateIsSymmPhaseCases.box_frame_box_empty (U := C * K * (W * N * w) * logLeNatAbs w) c3Impl (by omega) ws
    (MatrixTranslateIsSymmPhaseCases.ideal_le_valuation_bound (by omega) hW (by omega) hPointSubmoduleBound) (by ring)
  refine MatrixTranslateIsSymmPhaseCases.box_le_pow (MatrixTranslateIsSymmPhaseCases.box_frame_matching_transfer (by simpa using hKEqPeriodPair) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (add_identity_restrict ..)) (Nat.add_le_add_right b1_impl p.cm)
  · exact le_trans (le_of_eq (add_identity_restrict ..)) (Nat.add_le_add_right b2_impl p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end ArithmeticProofFramework.DyadicCycleBound
