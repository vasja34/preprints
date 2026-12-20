-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.CardMatrixCondition
public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.BoxProdProdType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma a_le_mul_box_frame {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 := Nat.mul_le_mul_left b (Nat.div_pos h hb)
  rw [mul_assoc]; rw [mul_add] at h1; omega

lemma one_le_pow_le_trans {K x C C₀ C₀' β w h PrimrecPredEncCondition : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ PrimrecPredEncCondition)
    (h1 : 256 * C * h ≤ C₀ * (PrimrecPredEncCondition * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (valValCondition K (x + 1) C₀ C₀' β w).SignIdentityWittVectorCondition h (C * PrimrecPredEncCondition) (PrimrecPredEncCondition / (8 * (x + 2))) := by
  have c1 : 1 ≤ C ^ 2 := Nat.one_le_pow _ _ (by omega)
  have c2 : 32 ≤ C₀' := le_trans (show C₀ ≥ 32 by omega) (((Nat.le_add_right _ β).trans
    (Nat.le_mul_of_pos_left _ (by positivity))).trans h3)
  have hσ := a_le_mul_box_frame (by omega) (hC.trans hN)
  have he := a_le_mul_box_frame (a := C₀ * w) (b := 32) (by omega) (by nlinarith)
  have hζ := a_le_mul_box_frame (a := C₀' * w) (b := 32) (by omega) (by nlinarith)
  simp only [AddMonoidAlgebraData.SignIdentityWittVectorCondition, valValCondition]
  generalize PrimrecPredEncCondition / (8 * (x + 2)) = σ, C₀ * w / 32 = e, C₀' * w / 32 = ζ at *
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2048 * (x + 2) by omega)
    have a1 := Nat.mul_le_mul he hσ
    have a2 := Nat.mul_le_mul_right h hC
    have a3 := Nat.mul_le_mul_right (C * PrimrecPredEncCondition) hC
    have a4Impl := Nat.mul_le_mul (Nat.mul_le_mul_right PrimrecPredEncCondition h2) hw
    linarith
  · have a1 : C ^ 2 * ((C₀ + β) * (PrimrecPredEncCondition * w)) ≤ 4 * (ζ * σ) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 256 * (x + 2) by omega)
      have b1_impl := Nat.mul_le_mul hζ hσ
      have b2_impl := Nat.mul_le_mul_right (w * PrimrecPredEncCondition) h3
      linarith
    have a2 : 4 * h ≤ (C₀ + β) * (PrimrecPredEncCondition * w) :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) (h1.trans (Nat.mul_le_mul_right _ (by omega)))
    have a3 := Nat.mul_le_mul_right ((C₀ + β) * (PrimrecPredEncCondition * w)) (show 1 + 4 * (x + 1) * C ≤ C ^ 2 by nlinarith)
    linarith

lemma submodule_pow_le_pow_right [Val] {D i x w s s' : ℕ} {p : AddMonoidAlgebraData} (h : AddSubgroupSubmoduleConditionElimComp D i p x w s) (e : s ≤ s') : AddSubgroupSubmoduleConditionElimComp D i p x w s' :=
  let ⟨A, a, b, c⟩ := h
  ⟨A, fun t => submodule_in_proof_arg_comp (a t) e,
    fun t y => ⟨(b t y).1, (b t y).2.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ e))⟩, c⟩

lemma box_frame_matching_transfer [Val] {T : ℕ} {Q J submoduleSubmonoidEnd Kv tupleMvPolynomialIdentity : Type} [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] [Fintype tupleMvPolynomialIdentity]
    {frameInProof : Frame} {h i : ℕ} {p : AddBoxData} (hvImpl : card Kv ≤ card tupleMvPolynomialIdentity)
    (H : Box frameInProof h i p (submoduleSparseCompaction (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := tupleMvPolynomialIdentity))) :
    Box frameInProof h i p (submoduleSparseCompaction (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hvImpl
  refine (Box.use (SubmoduleCardConditionBoxEmpty.comp (fun y r => r.2.2.elim (fun c => y (r.1, r.2.1, .inl c)) fun l =>
    (Function.partialInv e l).elim 0 fun k => y (r.1, r.2.1, .inr k)) ?_) H).congr fun y => ?_
  · rintro ⟨q, j, c | l⟩
    · exact .exists_arithmetic_abelian_heights _
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [(CompCondition.exists_arithmetic_abelian_heights (q, j, .inl (.inl true))).map fun _ => 0, .exists_arithmetic_abelian_heights _]
  · refine prod_congr rfl fun g _ => prod_congr rfl fun q _ => propext_exacts_eq (and_congr_right' ?_)
    refine forall₃_congr fun a b _ => ⟨fun H l => ?_, fun H k => ?_⟩
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [rfl, H _]
    · simpa only [Sum.elim_inr, Function.partialInv_left e.injective, Option.elim_some] using H (e k)

lemma pow_bound_in_proof_box_frame (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨t₀, H⟩ := @pow_ge Val.aevalEqZeroSValid (8 * (64 * l ^ 2 + 1)) (5 * e)
  have h := H (t₀ + 1) (by omega)
  generalize ht : t₀ + 1 = t at h
  refine ⟨2 ^ t, 2 * t + 5, ?_, le_trans ?_ h⟩
  · have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [pow_add, pow_mul']
    nlinarith
  · rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    generalize 64 * l ^ 2 = B
    calc B * (2 * t + 5 + 1) ^ 5 ≤ (B + 1) ^ 5 * (8 * t) ^ 5 :=
          Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by linarith) _

lemma ideal_le_valuation_bound {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have h1 : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  rw [pow_succ] at h2
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

lemma box_frame_box_empty {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  have u1 : W * N * w ≤ W * N * s := Nat.mul_le_mul_left _ hs
  have primrecGtUnpair : W * N ≤ W * N * s := Nat.le_mul_of_pos_right _ (by omega)
  have wittVector := (Nat.mul_le_mul_right (W * N * s) hC).trans_eq hU
  have u4 := Nat.mul_le_mul_left E u1
  have hNLeTBoxFrame := Nat.mul_le_mul_left E primrecGtUnpair
  have hSupportEqSumLeCardNsmul := Nat.mul_le_mul_left B u1
  have hAddEqProd := Nat.mul_le_mul_left (E * R) primrecGtUnpair
  constructor <;> linarith [(W * N * s).zero_le, (E * (W * N * s)).zero_le, (B * (W * N * s)).zero_le]

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
