-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AlgebraMapIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

lemma submodule_gt_valuation_le_one {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, CompCondition (a · i))
    (hb : ∀ i, CompCondition (b · i)) (hvImpl : CompCondition v) (ho : CompCondition o) :
    HasSubmoduleBound (10 * n + 5) fun x => adjoinEqTop (o x = adjoinEqTop (v x = 1 ∧ a x = b x)) := by
  have w : ∀ t, CompCondition fun x : ι ⊕ Bool → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : CompCondition ci) t => DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const n (fun i => (ha i).support_eq_algebra_map Sum.inl)
    (fun i => (hb i).support_eq_algebra_map Sum.inl) h (w t)
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_host (cmp (CompCondition.const 0) false) (cmp (hvImpl.support_eq_algebra_map Sum.inl) true))
    (submodule_gt_arg_comp (ho.support_eq_algebra_map Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => adjoinEqTop (normedFieldEqNorm (a x) < normedFieldEqNorm (b x) ∨ normedFieldEqNorm (a x) = normedFieldEqNorm (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, iff_a_identity,
    ← injective_in_proof.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize normedFieldEqNorm (a x) = A, normedFieldEqNorm (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)
abbrev SubmoduleMatrixArithmeticAction := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.Cc ⊕ 𝓛.MatrixSubmodule × Fin 𝓛.b ⊕ Fin 𝓛.SubmoduleMatrixCondition
abbrev ElimZeroCondition := ((𝓛.SubmoduleMatrixArithmeticAction ⊕ Option 𝓛.SubmoduleValuationSubringAlgebraMapIdentity) ⊕ 𝓛.MatrixSubmoduleValuationSubring) ⊕ Fin 𝓛.T

def InrInlConditionMatrixSubmoduleValuationSubring (y : 𝓛.SubmoduleMatrixArithmeticAction → F) (ok : F) (rw : 𝓛.SubmoduleValuationSubringAlgebraMapIdentity → F) (ar : 𝓛.MatrixSubmoduleValuationSubring → F) (ad : BinaryVector 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.elimInlAlgebraMapIdentity c rw (𝓛.valuationSubringSumProductFormulas c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def matrixSubmoduleValuationSubringSumProductFormulas (rw : 𝓛.SubmoduleValuationSubringAlgebraMapIdentity → F) (ar : 𝓛.MatrixSubmoduleValuationSubring → F) (ad : BinaryVector 𝓛.T) :
    𝓛.MatrixSubmodule × Fin 𝓛.b ⊕ (𝓛.MatrixSubmodule ⊕ 𝓛.MatrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.ValuationSubringToLexSrc → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.valuationSubringAlgebraMapIdentity rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.SubmoduleMatrixArithmeticAction → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.SubmoduleValuationSubringAlgebraMapIdentity → F}
  {ar : (ι → F) → 𝓛.MatrixSubmoduleValuationSubring → F} {ad : (ι → F) → BinaryVector 𝓛.T}

lemma exacts_sum_bound_gt (hrw : ∀ k, CompCondition (rw · k)) (sumBound : ∀ k, CompCondition (ad · k)) (u k) :
    CompCondition fun x => 𝓛.valuationSubringAlgebraMapIdentity (rw x) (ad x) u k := by
  rcases k with o | t | t
  exacts [hrw _, sumBound _, CompCondition.const (𝓛.cn u t)]
lemma exacts_const_gt (hrw : ∀ k, CompCondition (rw · k)) (completionEqZero : ∀ k, CompCondition (ar · k)) (sumBound : ∀ k, CompCondition (ad · k)) (c i k) :
    CompCondition fun x => 𝓛.valuationSubringSumProductFormulas c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, CompCondition.const _, hrw _]
  exacts [completionEqZero _, completionEqZero _, exacts_sum_bound_gt hrw sumBound _ _]
lemma exacts_sum_bound_gt_matrix_submodule_valuation_subring (hrw : ∀ k, CompCondition (rw · k)) (completionEqZero : ∀ k, CompCondition (ar · k)) (sumBound : ∀ k, CompCondition (ad · k)) (k) :
    CompCondition fun x => 𝓛.matrixSubmoduleValuationSubringSumProductFormulas (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, exacts_sum_bound_gt hrw sumBound _ _, completionEqZero _]

lemma submodule_gt_matrix_submodule_valuation_subring (c) {d : (ι → F) → 𝓛.ValuationSubringValuationCondition → 𝓛.ValuationSubringToLexSrc → F} {z : (ι → F) → 𝓛.Cc → F} (hrw : ∀ k, CompCondition (rw · k))
    (hd : ∀ i k, CompCondition (d · i k)) (hz : ∀ k, CompCondition (z · k)) (k) :
    HasSubmoduleBound (10 * 𝓛.b + 5) fun x => adjoinEqTop (z x k = 𝓛.elimInlAlgebraMapIdentity c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact submodule_in_proof_arg_comp (submodule_gt_arg_comp (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact submodule_in_proof_arg_comp (submodule_gt_arg_comp (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = adjoinEqTop i.isLeft * b) (by omega)
  · exact submodule_gt_valuation_le_one (fun t => hd i (.inl (some t))) (fun t => CompCondition.const (valuationLeOne 𝓛.b c t)) (hd _ _) (hz _)
  · exact submodule_in_proof_arg_comp (submodule_gt_arg_comp (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma submodule_gt_completion_eq_zero (hy : ∀ k, CompCondition (y · k)) (hok : CompCondition ok) (hrw : ∀ k, CompCondition (rw · k)) (completionEqZero : ∀ k, CompCondition (ar · k))
    (sumBound : ∀ k, CompCondition (ad · k)) :
    HasSubmoduleBound (1 + ((𝓛.H + 1) * (card 𝓛.Cc * (10 * 𝓛.b + 5)) + (card 𝓛.MatrixSubmodule * 𝓛.b + 𝓛.SubmoduleMatrixCondition)))
      fun x => adjoinEqTop (𝓛.InrInlConditionMatrixSubmoduleValuationSubring (y x) (ok x) (rw x) (ar x) (ad x)) :=
  submodule_in_proof_arg_comp (submodule_gt_host (submodule_gt_arg_comp hok hok hok fun a _ _ => a = 1) (submodule_gt_host
    (submodule_gt fun c => submodule_gt fun k =>
      submodule_gt_matrix_submodule_valuation_subring c hrw (exacts_const_gt hrw completionEqZero sumBound c) (fun k => hy (.inr (.inl (c, k)))) k) (submodule_gt_host
    (submodule_gt fun q => submodule_gt fun t => submodule_gt_arg_comp (hy _) (hrw _) hok fun a b _ => a = b)
    (submodule_gt fun r => submodule_gt_arg_comp (hy _) (hrw _) hok fun a b _ => a = b)))) (by simp)
end
end MatrixSubmoduleSrcData

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} {p : ShapeKindData 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.SubringLamCondition)
include hb ok

lemma inr_iff_matrix_submodule_valuation_subring (hψ : 𝓛.InjectiveInlCondition) (g : BinaryVector 𝓛.T) (y : 𝓛.SubmoduleMatrixArithmeticAction → F) :
    𝓛.InrInlConditionMatrixSubmoduleValuationSubring y 1 (p.submoduleMatrixSubmodule g) (p.algebraMapIdentitySumProductFormulas g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.valuationBoundCharTwoMid c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.centerInvariant (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = adjoinEqTop (p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.submoduleMatrixSubmodule g (.inr (u, none)) = adjoinEqTop (p.matrixSubmoduleSubmodule (g, u) ≠ none) := fun u => by
    simp only [submoduleMatrixSubmodule, Sum.elim_inr]
    rcases p.matrixSubmoduleSubmodule (g, u) with _ | c <;> simp
  simp only [MatrixSubmoduleSrcData.InrInlConditionMatrixSubmoduleValuationSubring, true_and, inr_eq_center_invariant ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.elim_inl_iff_valuation_bound (null_condition_valuation_subring hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma key_matrix_submodule_gt {Θ : (BinaryVector 𝓛.T → 𝓛.MatrixSubmodule × Fin 𝓛.b ⊕ (𝓛.MatrixSubmodule ⊕ 𝓛.MatrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.ValuationSubringToLexSrc → F) → SubmoduleAddMonoidAlgebraFrame}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule | normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule, normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = adjoinEqTop (∀ g p v, x g (.inr (.inr p, v)) = existsMatrixFull (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : BinaryVector 𝓛.T → 𝓛.MatrixSubmoduleValuationSubring → F) : Θ (fun g => 𝓛.matrixSubmoduleValuationSubringSumProductFormulas (p.submoduleMatrixSubmodule g) (ar g) g) = adjoinEqTop (ar = p.algebraMapIdentitySumProductFormulas) := by
  have key : ∀ (o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule) t, 𝓛.matrixSubmoduleValuationSubringSumProductFormulas (p.submoduleMatrixSubmodule o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.centerInvariant o t :=
    fun o t => inr_eq_center_invariant ok ..
  rw [hΘ _ (by simpa only [key] using matrix_submodule_le_pow hb ok) (by simpa only [key] using center_invariant_lt_add hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end ShapeKindData

lemma MatrixSubmoduleSrcData.card_bound_matrix_submodule_valuation_subring (𝓛 : MatrixSubmoduleSrcData) (h6Impl : 𝓛.b ≤ 𝓛.T) : card 𝓛.SubmoduleValuationSubringAlgebraMapIdentity ≤ (𝓛.H + 1) * card 𝓛.Cc := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.TwoNegCondition = w, card 𝓛.Ls = l, card 𝓛.submoduleMatchingTransfer = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.SubmoduleMatrixCondition * 2 + 𝓛.matrixValFrameCellsData)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.ratFuncSubmodule + (𝓛.SubmoduleMatrixCondition * 2 + 𝓛.matrixValFrameCellsData))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.ratFuncSubmodule + (𝓛.SubmoduleMatrixCondition * 2 + 𝓛.matrixValFrameCellsData)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma MatrixSubmoduleSrcData.add_le_card_matrix_submodule_valuation_subring (𝓛 : MatrixSubmoduleSrcData) : 𝓛.ratFuncSubmodule + 𝓛.SubmoduleMatrixCondition ≤ card 𝓛.Cc := by
  have : card 𝓛.ValuationSubringValuationCondition * 1 ≤ card 𝓛.ValuationSubringValuationCondition * card (Bool ⊕ 𝓛.SubmoduleSubmonoidEnd) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.ratFuncSubmodule + 𝓛.SubmoduleMatrixCondition ≤ card 𝓛.ValuationSubringValuationCondition := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.ValuationSubringValuationCondition]; omega

lemma MatrixSubmoduleSrcData.card_strict_bound_matrix_submodule_valuation_subring {𝓛 : MatrixSubmoduleSrcData} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.MatrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.SubmoduleValuationSubringAlgebraMapIdentity) < x ∧ card 𝓛.MatrixSubmoduleValuationSubring ≤ x ∧
      c * card 𝓛.MatrixSubmodule * (card 𝓛.ValuationSubringToLexSrc + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.Cc * (10 * 𝓛.b + 5)) + (card 𝓛.MatrixSubmodule * 𝓛.b + 𝓛.SubmoduleMatrixCondition)) ≤ x := by
  have raw := 𝓛.card_bound_matrix_submodule_valuation_subring h6Impl
  have limUnderAtTop : 𝓛.ratFuncSubmodule + 𝓛.SubmoduleMatrixCondition ≤ (𝓛.H + 1) * card 𝓛.Cc := 𝓛.add_le_card_matrix_submodule_valuation_subring.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.ValuationSubringToLexSrc ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.MatrixSubmoduleValuationSubring = (card 𝓛.MatrixSubmodule + 𝓛.ratFuncSubmodule) * card 𝓛.ValuationSubringToLexSrc := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have primrecGtPair : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have primrecGt : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.Cc + c * card 𝓛.MatrixSubmodule + card 𝓛.MatrixSubmodule + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans primrecGt)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.Cc + card 𝓛.MatrixSubmodule + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.Cc = n, card 𝓛.MatrixSubmodule = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem good_gt {𝓛 : MatrixSubmoduleSrcData} {x c : ℕ} (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleConditionCenterInvariant c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6Impl : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.MatrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x)
    (h8Impl : x ≤ 2 ^ 𝓛.T) : StarCastGtCondition (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : BinaryVector 𝓛.T → 𝓛.SubmoduleMatrixArithmeticAction → F) =>
      adjoinEqTop (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.card_bound_card_condition fun g k => y g (.inl k)).valuationBoundCharTwoMid c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.card_bound_card_condition fun g k => y g (.inl k)).centerInvariant (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          adjoinEqTop ((P.card_bound_card_condition fun g k => y g (.inl k)).matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, s3Impl, s4Impl⟩ := MatrixSubmoduleSrcData.card_strict_bound_matrix_submodule_valuation_subring h5 h6Impl h7
  obtain ⟨Θ, hΘ, hEqMatrixSubmoduleValuationSubring⟩ := hn 𝓛.ValuationSubringToLexSrc
  have hrw : ∀ k, CompCondition fun z : 𝓛.ElimZeroCondition → F => z (.inl (.inl (.inr (some k)))) := fun _ => CompCondition.exists_arithmetic_abelian_heights _
  have completionEqZero : ∀ k, CompCondition fun z : 𝓛.ElimZeroCondition → F => z (.inl (.inr k)) := fun _ => CompCondition.exists_arithmetic_abelian_heights _
  have sumBound : ∀ k, CompCondition fun z : 𝓛.ElimZeroCondition → F => z (.inr k) := fun _ => CompCondition.exists_arithmetic_abelian_heights _
  have loc := StarCastGtCondition.det_log (T := 𝓛.T) (I := GoodCardBoundSubmoduleSrcData 𝓛 x) (submodule_in_proof_arg_comp (MatrixSubmoduleSrcData.submodule_gt_completion_eq_zero (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => CompCondition.exists_arithmetic_abelian_heights _) (CompCondition.exists_arithmetic_abelian_heights (.inl (.inl (.inr none)))) hrw completionEqZero sumBound) s4Impl)
  have psi := (StarCastGtCondition.subring_linear_map (I := GoodCardBoundSubmoduleSrcData 𝓛 x) (matrix_in_proof_add_bound.mono hΘ s3Impl)).comp _ (MatrixSubmoduleSrcData.exacts_sum_bound_gt_matrix_submodule_valuation_subring hrw completionEqZero sumBound)
  refine (StarCastGtCondition.inst_mul_identity_card h5 ((psi.mul loc).full_eq_single fun _ g => g).mpr_in_proof Sum.inl _ (fun P => P.fn) s1 h8Impl).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prod_identity, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, one_identity_convex_hull_perimeters, one_mul, ShapeKindData.key_matrix_submodule_gt hb (P.ok _ hg) hEqMatrixSubmoduleValuationSubring, sum_identity_bool, ShapeKindData.inr_iff_matrix_submodule_valuation_subring hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, value_eq_zero_equivalence_loc, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [value_eq_zero_convex_hull_perimeters fun h => zero_ne_one (h 0).1, mul_zero]

end
end ArithmeticProofFramework.DyadicCycleBound
