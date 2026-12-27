-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.MvPolynomialIdentity
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable {H G Bl matrixCenterInvariant N : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixCenterInvariant] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : MatrixSubmoduleGoodFailData H G matrixCenterInvariant ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : Bl × N ≃ BinaryVector l) (v₀ : H) (i₀ : G)
  (e : MatrixSubmoduleSrcData κ H Bl matrixCenterInvariant ((Bool × Fin β) × N) (BinaryVector l)) (e' : H × Bool × Fin β ≃ Fin r)

def expIntegral (x : H → Bool × Fin β → SubmoduleIdealMvPowerSeries l) (b : Bl) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def rowCond (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → SubmoduleIdealMvPowerSeries l) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.pNeNatDegree e (a (.inr ((false, i₀), 0))) else 1) * T.existsIdealMvPolynomial e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def inlUniformBounds (κ : ℕ) (s : ThreeSymbols) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → SubmoduleIdealMvPowerSeries l) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (adjoinEqTop (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.inlGt fl κ s (expIntegral ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def submoduleExponentialIntegral : ((Bl → (H × G) × Fin ld × N → F) × (H × G → SubmoduleIdealMvPowerSeries l)) ≃ (H × G → Fin (ld + 1) → SubmoduleIdealMvPowerSeries l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma submodule_eq_inl_gt_exponential_integral (h : SubmonoidMatrix fl) (x : H → Bool × Fin β → SubmoduleIdealMvPowerSeries l) :
    ∑ θ : H × G → Fin (ld + 1) → SubmoduleIdealMvPowerSeries l, ∏ v, rowCond T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (evalEqZeroCondNonemptyOfCardLe fl v q.1) q.2) =
      T.inlGt fl κ none (expIntegral ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (submoduleExponentialIntegral ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine sum_congr rfl fun u _ => ?_
  simp only [rowCond, submoduleExponentialIntegral, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [prod_eq_sum_fail_perm h i₀ fun v Θ => (if v = v₀ then T.pNeNatDegree e Θ else 1) * T.existsIdealMvPolynomial e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl

variable {fl} in
lemma submodule_eq_inl_gt_equality_gadgets (h : SubmonoidMatrix fl) (s : ThreeSymbols) (x : H → Bool × Fin β → SubmoduleIdealMvPowerSeries l) :
    ∑ θ : H × G → Fin r → SubmoduleIdealMvPowerSeries l, ∏ v, inlUniformBounds T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (evalEqZeroCondNonemptyOfCardLe fl v q.1) q.2) =
      T.inlGt fl κ s (expIntegral ε x) := by
  have : Nonempty H := ⟨v₀⟩
  simp only [inlUniformBounds, Sum.elim_inl, Sum.elim_inr]
  rw [prod_eq_sum_fail_perm h i₀ fun v (Θ : Fin r → SubmoduleIdealMvPowerSeries l) => adjoinEqTop (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.inlGt fl κ s (expIntegral ε fun u t => Θ (e' (u, t))) else 1]
  have key : ∀ Θ : Fin r → SubmoduleIdealMvPowerSeries l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, prod_identity, prod_ite_eq', mem_univ, ite_true, key, sum_identity_bool, Equiv.symm_apply_apply]

variable [Val] {T} (hd : HasSubmoduleBound 1 T.TotalDegreeValuationSubringConditionMvPolynomialIdentity) (hvImpl : ∀ v, HasSubmoduleBound 1 (T.artinLSeriesFilter v))
  (hF : MatrixPosCardBitsData H G Bl matrixCenterInvariant ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma submodule_gt_exponential_integral {ι : Type} {s : ℕ} {Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : HasSubmoduleBound s Φ) (p : Prop) [Decidable p] :
    HasSubmoduleBound s fun x => if p then Φ x else 1 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false]
  exacts [h, one_gt]

include hd hvImpl hF
lemma card_row_cond (v : H) :
    SubmoduleBinaryPolynomial ((2 * card G + 1) * 2 ^ l + 400404 * mvPolynomialIdentity (card Bl) R σ) (rowCond T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × BinaryVector l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine submodule_in_proof_arg_comp ((submodule_gt fun p : Bool × G => submodule_gt_lie_subalgebra_lie_span (K := BinaryVector l) (fun _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ => CompCondition.exists_arithmetic_abelian_heights _).mul
    ((submodule_gt_exponential_integral (submodule_gt_matrix_submodule_src_data hd hF e fun _ => CompCondition.exists_arithmetic_abelian_heights _) _).mul
      (submodule_card_slots_idle hvImpl hF e v (fun _ => CompCondition.exists_arithmetic_abelian_heights _) (fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ _ => CompCondition.exists_arithmetic_abelian_heights _))) (le_of_eq ?_)
  simp
  ring

lemma card_inl_exponential_integral (t₀ : Fin β) (s : ThreeSymbols) (v : H) :
    SubmoduleBinaryPolynomial ((2 * card G * r + 2 * β) * 2 ^ l + 402 * mvPolynomialIdentity (card Bl) R σ) (inlUniformBounds T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × BinaryVector l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((submodule_gt fun p : Bool × G => submodule_gt fun t : Fin r => submodule_gt_lie_subalgebra_lie_span (K := BinaryVector l)
      (fun k => CompCondition.exists_arithmetic_abelian_heights (Sum.inr (p, t), k)) fun k => CompCondition.exists_arithmetic_abelian_heights (Sum.inr ((false, i₀), t), k)).mul
    ((submodule_gt fun t : Bool × Fin β => submodule_gt_lie_subalgebra_lie_span (K := BinaryVector l) (fun k => CompCondition.exists_arithmetic_abelian_heights (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => CompCondition.exists_arithmetic_abelian_heights (Sum.inl t, k)).mul (submodule_gt_exponential_integral (submodule_gt_inl_gt hd hvImpl hF fl s (X := fun a => expIntegral ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [inlUniformBounds, funext_iff (β := fun _ : Fin r => SubmoduleIdealMvPowerSeries l)]

include ε v₀ i₀ e in
lemma submodule_eq_inl_gt {fl} (h : SubmonoidMatrix fl) (hβ : 0 < β) : ∃ A : LevelReduction.LogHeightCondition (SubmoduleIdealMvPowerSeries l) H G β ld,
    (∀ (x : H → Bool × Fin β → SubmoduleIdealMvPowerSeries l) s, ∑ θ : H × G → Fin (LevelReduction.elimCardOrderReductionHypotheses (card H) β ld s) → SubmoduleIdealMvPowerSeries l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (evalEqZeroCondNonemptyOfCardLe fl v q.1) q.2) = T.inlGt fl κ s (expIntegral ε x)) ∧
    ∀ s v, SubmoduleBinaryPolynomial ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * mvPolynomialIdentity (card Bl) R σ) (A s v) := by
  let e' : H × Bool × Fin β ≃ Fin (2 * β * card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => rowCond T ε v₀ i₀ e
    | some c => inlUniformBounds T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [submodule_eq_inl_gt_exponential_integral T ε v₀ i₀ e h x, submodule_eq_inl_gt_equality_gadgets T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact submodule_in_proof_arg_comp (card_row_cond ε v₀ i₀ e hd hvImpl hF v) (by gcongr; nlinarith [Nat.zero_le (card G * (2 * β * card H))])
    · exact submodule_in_proof_arg_comp (card_inl_exponential_integral fl ε v₀ i₀ e' hd hvImpl hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
