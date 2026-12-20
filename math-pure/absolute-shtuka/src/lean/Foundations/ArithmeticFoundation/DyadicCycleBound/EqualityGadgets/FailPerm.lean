-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.CondFail

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable {H G Bl matrixCenterInvariant L Y P : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixCenterInvariant] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def evalEqZeroCondNonemptyOfCardLe (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure MatrixSubmoduleGoodFailData (H G matrixCenterInvariant L Y : Type) where
  TotalDegreeValuationSubringConditionMvPolynomialIdentity : ((DualNumber ⊕ matrixCenterInvariant) ⊕ H × L → F) → SubmoduleAddMonoidAlgebraFrame
  artinLSeriesFilter : H → ((DualNumber ⊕ matrixCenterInvariant) ⊕ L ⊕ (Bool × G) × Y → F) → SubmoduleAddMonoidAlgebraFrame
  good : ∀ c y, c fail ≠ 1 → TotalDegreeValuationSubringConditionMvPolynomialIdentity (Sum.elim c y) = 1

variable (T : MatrixSubmoduleGoodFailData H G matrixCenterInvariant L Y) (fl : G → Equiv.Perm H)

def MatrixSubmoduleGoodFailData.detEqFromCols (c : DualNumber ⊕ matrixCenterInvariant → F) (x : H × L → F) (u : (H × G) × Y → F) : SubmoduleAddMonoidAlgebraFrame :=
  T.TotalDegreeValuationSubringConditionMvPolynomialIdentity (Sum.elim c x) * ∏ v, T.artinLSeriesFilter v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2)))
def MatrixSubmoduleGoodFailData.inlGt (κ : ℕ) (s : ThreeSymbols) (X : Bl → H × L → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ c : Bl → DualNumber ⊕ matrixCenterInvariant → F, adjoinEqTop (ElimCondCardCondition κ s c) * ∏ b, ∑ u, T.detEqFromCols fl (c b) (X b) u

def MatrixSubmoduleGoodFailData.zModFailPerm (c : Bl → DualNumber ⊕ matrixCenterInvariant → F) (sl : Fin (2 * κ) → H × L → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ y : Bl × H × L → F, adjoinEqTop ((∀ q : Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = submoduleGtAct (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.TotalDegreeValuationSubringConditionMvPolynomialIdentity (Sum.elim (c b) fun p => y (b, p))

lemma MatrixSubmoduleGoodFailData.z_mod_fail_perm {c : Bl → DualNumber ⊕ matrixCenterInvariant → F} (h : ElimCondCardCondition κ none c) (X : Bl → H × L → F) :
    T.zModFailPerm (κ := κ) c (fun i => submoduleGtAct (fun b => c b fail = 1) X i) = ∏ b, T.TotalDegreeValuationSubringConditionMvPolynomialIdentity (Sum.elim (c b) (X b)) := by
  let := Val.aevalEqZeroSValid
  let y₀ : Bl × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : Bl × H × L → F, ((∀ q : Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      submoduleGtAct (fun b => c b fail = 1) X i = submoduleGtAct (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : finrankLeMinpoly (fun b => c b fail = 1) q.1 < 2 * κ :=
          (card_lt_card_equiv_fin_lt (S := fun b => c b fail = 1) hq).trans_le (by convert h.fail_le_mul)
        have := h2 ⟨_, hlt⟩
        rw [dif_pos_dif_neg_eq (S := fun b => c b fail = 1) hq, dif_pos_dif_neg_eq (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold submoduleGtAct
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [MatrixSubmoduleGoodFailData.zModFailPerm, key, sum_identity_bool]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev MatrixSubmoduleSrcData (κ : ℕ) (H Bl matrixCenterInvariant L P : Type) := Bl × (DualNumber ⊕ matrixCenterInvariant) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : MatrixSubmoduleSrcData κ H Bl matrixCenterInvariant L P)
def MatrixSubmoduleGoodFailData.pNeNatDegree (Θ : P → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (adjoinEqTop (ElimCondCardCondition κ none fun b k => Θ (e (.inl (b, k)))) *
    T.zModFailPerm (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def MatrixSubmoduleGoodFailData.existsIdealMvPolynomial (v : H) (Θ : P → F) (x : Bl → L → F) (w : Bl → (Bool × G) × Y → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = submoduleGtAct (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.artinLSeriesFilter v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma MatrixSubmoduleGoodFailData.ring (X : Bl → H × L → F) :
    ∑ u : Bl → (H × G) × Y → F, ∑ Θ : P → F, T.pNeNatDegree e Θ *
      ∏ v, T.existsIdealMvPolynomial e v Θ (fun b l => X b (v, l)) (fun b p => u b (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2)) = T.inlGt fl κ none X := by
  rw [sum_comm]
  let Φ : (Bl × (DualNumber ⊕ matrixCenterInvariant) ⊕ Fin (2 * κ) × H × L → F) → SubmoduleAddMonoidAlgebraFrame := fun a =>
    adjoinEqTop (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = submoduleGtAct (fun b => a (.inl (b, fail)) = 1) X i) *
      (adjoinEqTop (ElimCondCardCondition κ none fun b k => a (.inl (b, k))) * T.zModFailPerm (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : Bl → (H × G) × Y → F, ∏ b, ∏ v, T.artinLSeriesFilter v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : Bl → (H × G) × Y → F, T.pNeNatDegree e Θ *
      ∏ v, T.existsIdealMvPolynomial e v Θ (fun b l => X b (v, l)) (fun b p => u b (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2)) =
      adjoinEqTop (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [MatrixSubmoduleGoodFailData.pNeNatDegree, MatrixSubmoduleGoodFailData.existsIdealMvPolynomial, Φ, prod_mul_distrib, prod_identity, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, propext_exacts_eq (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = submoduleGtAct (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : Bl → Prop) i v l, submoduleGtAct S (fun b l => X b (v, l)) i l = submoduleGtAct S X i (v, l) := fun S i v l => by
        unfold submoduleGtAct; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [range_identity_tactic_sign_type 0 e e.injective Φ, inl_eq_sum, MatrixSubmoduleGoodFailData.inlGt, ← sum_identity_tactic_sign_type]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [sum_identity_tactic_sign_type fun sl : Fin (2 * κ) → H × L → F => adjoinEqTop (∀ i : Fin (2 * κ), sl i =
    submoduleGtAct (fun b => c (b, fail) = 1) X i) * (adjoinEqTop (ElimCondCardCondition κ none fun b k => c (b, k)) * T.zModFailPerm (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => submoduleGtAct (fun b => c (b, fail) = 1) X i), sum_identity_bool]
  by_cases hc : ElimCondCardCondition κ none fun b k => c (b, k)
  · rw [T.z_mod_fail_perm hc, mul_assoc, sum_identity_cond_false fun b (u : (H × G) × Y → F) => ∏ v, T.artinLSeriesFilter v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [MatrixSubmoduleGoodFailData.detEqFromCols, mul_sum]
  · simp only [value_eq_zero_convex_hull_perimeters hc, zero_mul]

def SubmonoidMatrix (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma prod_eq_sum_fail_perm {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : SubmonoidMatrix fl) (i₀ : G) (f : H → Z → SubmoduleAddMonoidAlgebraFrame) :
    ∑ θ : H × G → Z, ∏ v, (adjoinEqTop (∀ p, θ (evalEqZeroCondNonemptyOfCardLe fl v p) = θ (evalEqZeroCondNonemptyOfCardLe fl v (false, i₀))) * f v (θ (evalEqZeroCondNonemptyOfCardLe fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra hNeInProof
  have h1 : ∀ v p, θ (evalEqZeroCondNonemptyOfCardLe fl v p) = θ (v, i₀) := fun v =>
    prod_identity_indep (left_ne_zero_of_mul fun h0 => hNeInProof (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [evalEqZeroCondNonemptyOfCardLe, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
