-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.FailPerm

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable [Val] {H G Bl matrixCenterInvariant L Y P ι : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixCenterInvariant] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure MatrixPosCardBitsData (H G Bl matrixCenterInvariant L Y : Type) [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixCenterInvariant] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card Bl
  slots : 2 * κ ≤ card Bl
  log : 2 * card Bl ≤ 2 ^ σ
  bits : card (DualNumber ⊕ matrixCenterInvariant) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def mvPolynomialIdentity (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma add_bound_mv_polynomial_identity (m R σ : ℕ) : m * R + m * (σ + 1) ≤ mvPolynomialIdentity m R σ := by
  rw [mvPolynomialIdentity, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : MatrixSubmoduleGoodFailData H G matrixCenterInvariant L Y} (hd : HasSubmoduleBound 1 T.TotalDegreeValuationSubringConditionMvPolynomialIdentity) (hvImpl : ∀ v, HasSubmoduleBound 1 (T.artinLSeriesFilter v)) (hF : MatrixPosCardBitsData H G Bl matrixCenterInvariant L Y κ σ R)
include hF

lemma submodule_gt_mv_polynomial_identity {c : (ι → F) → Bl → DualNumber ⊕ matrixCenterInvariant → F} (hc : ∀ j k, CompCondition (c · j k)) (s : ThreeSymbols) :
    HasSubmoduleBound (400 * mvPolynomialIdentity (card Bl) R σ) fun x => adjoinEqTop (ElimCondCardCondition κ s (c x)) := by
  refine submodule_in_proof_arg_comp (submodule_gt_cond_fail (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := add_bound_mv_polynomial_identity (card Bl) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card Bl + 1 ≤ 2 * card Bl by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card Bl * R)]

lemma submodule_gt_out_mv_polynomial_identity {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → Bl → F} {val : (ι → F) → Bl → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, CompCondition (act · j)) (h1 : ∀ j k, CompCondition (val · j k))
    (h2 : ∀ j k, CompCondition (out · j k)) : HasSubmoduleBound (200000 * mvPolynomialIdentity (card Bl) R σ) fun x =>
      adjoinEqTop (∀ i : Fin (2 * κ), out x i = submoduleGtAct (act x · = 1) (val x) i) := by
  have := hF.slots
  refine submodule_in_proof_arg_comp (act_out_matrix_add_bound ι Bl K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card Bl) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [mvPolynomialIdentity]; ring

include hd in
lemma submodule_gt_z_mod {c : (ι → F) → Bl → DualNumber ⊕ matrixCenterInvariant → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, CompCondition (c · j k))
    (hs : ∀ j k, CompCondition (sl · j k)) : HasSubmoduleBound (200003 * mvPolynomialIdentity (card Bl) R σ) fun x => T.zModFailPerm (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, CompCondition fun x : ι ⊕ Bl × H × L → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  refine submodule_in_proof_arg_comp (submodule_card (B := Bl × H × L) ((submodule_gt_host
    (submodule_gt fun q : Bl × H × L => submodule_gt_arg_comp ((hc q.1 fail).support_eq_algebra_map Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (submodule_gt_out_mv_polynomial_identity hF (K := H × L) (by omega) (fun j => (hc j fail).support_eq_algebra_map Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).support_eq_algebra_map Sum.inl)).mul (submodule_gt_prod fun b : Bl => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).support_eq_algebra_map Sum.inl, w _]
  · have := add_bound_mv_polynomial_identity (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card Bl) (show 1 ≤ R by omega)
    rw [Fintype.card_prod Bl]
    omega

include hd in
lemma submodule_gt_matrix_submodule_src_data (e : MatrixSubmoduleSrcData κ H Bl matrixCenterInvariant L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, CompCondition (Θ · p)) :
    HasSubmoduleBound (card P + 200403 * mvPolynomialIdentity (card Bl) R σ) fun x => T.pNeNatDegree e (Θ x) :=
  submodule_in_proof_arg_comp ((submodule_gt fun p : P => submodule_gt_arg_comp (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((submodule_gt_mv_polynomial_identity hF (fun _ _ => hΘ _) none).mul (submodule_gt_z_mod hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include hvImpl in
lemma submodule_card_slots_idle (e : MatrixSubmoduleSrcData κ H Bl matrixCenterInvariant L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → Bl → L → F}
    {w : (ι → F) → Bl → (Bool × G) × Y → F} (hΘ : ∀ p, CompCondition (Θ · p)) (hx : ∀ b l, CompCondition (x · b l))
    (hw : ∀ b l, CompCondition (w · b l)) : HasSubmoduleBound (200001 * mvPolynomialIdentity (card Bl) R σ) fun a => T.existsIdealMvPolynomial e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine submodule_in_proof_arg_comp ((submodule_gt_out_mv_polynomial_identity hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (submodule_gt_prod fun b : Bl => (hvImpl v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := add_bound_mv_polynomial_identity (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show 1 ≤ R by omega)
    omega

omit hF in
include hd hvImpl in
lemma submodule_gt_sum_mv_polynomial_identity (fl : G → Equiv.Perm H) {c : (ι → F) → DualNumber ⊕ matrixCenterInvariant → F} {x : (ι → F) → H × L → F} (hc : ∀ k, CompCondition (c · k))
    (hx : ∀ k, CompCondition (x · k)) : HasSubmoduleBound (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.detEqFromCols fl (c a) (x a) u := by
  refine submodule_card (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (submodule_gt_prod fun v : H => (hvImpl v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).support_eq_algebra_map Sum.inl, (hx k).support_eq_algebra_map Sum.inl]
  · rintro (k | k | k); exacts [(hc k).support_eq_algebra_map Sum.inl, (hx _).support_eq_algebra_map Sum.inl, CompCondition.exists_arithmetic_abelian_heights _]

include hd hvImpl in
lemma submodule_gt_inl_gt (fl : G → Equiv.Perm H) (s : ThreeSymbols) {X : (ι → F) → Bl → H × L → F} (hX : ∀ b k, CompCondition (X · b k)) :
    HasSubmoduleBound (402 * mvPolynomialIdentity (card Bl) R σ) fun a => T.inlGt fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, CompCondition fun x : ι ⊕ Bl × (DualNumber ⊕ matrixCenterInvariant) → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  refine (submodule_card (B := Bl × (DualNumber ⊕ matrixCenterInvariant)) ((submodule_gt_mv_polynomial_identity hF (fun j k => w (j, k)) s).mul
    (submodule_gt_prod fun b : Bl => submodule_gt_sum_mv_polynomial_identity hd hvImpl fl (fun k => w (b, k)) fun k => (hX b k).support_eq_algebra_map Sum.inl))).mono ?_ fun a => ?_
  · have := add_bound_mv_polynomial_identity (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show card (DualNumber ⊕ matrixCenterInvariant) ≤ R by omega)
    have := Nat.mul_le_mul_left (card Bl) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod Bl]
    omega
  · rw [MatrixSubmoduleGoodFailData.inlGt, ← sum_identity_tactic_sign_type]; rfl

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
