-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.BoxEmpty
public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.FlatCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma prod_gt_is_algebraic_intermediate_field {ValuationSubringValuationCondition Λ A matrixCenterInvariant : Type} [Fintype ValuationSubringValuationCondition] [Fintype A] [Fintype matrixCenterInvariant] {sd : Λ → Bool} (G : (Λ → F) → A → SubmoduleAddMonoidAlgebraFrame)
    (nm : (Λ → F) → A → matrixCenterInvariant → F) (b : (matrixCenterInvariant → F) → ℝ)
    (hb : ∀ ν, CutOutInWeightImpl sd (b ν) fun z => ∑ a, adjoinEqTop (nm z a = ν) * G z a) (P : (ValuationSubringValuationCondition → Λ → F) → (ValuationSubringValuationCondition → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    CutOutInWeightImpl (fun p : ValuationSubringValuationCondition × Λ => sd p.2) (B + (card ValuationSubringValuationCondition * card matrixCenterInvariant : ℕ)) fun z =>
      ∑ a : ValuationSubringValuationCondition → A, adjoinEqTop (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let IsDisjointFromCenters : (ValuationSubringValuationCondition → matrixCenterInvariant → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, CutOutInWeightImpl (fun p : ValuationSubringValuationCondition × Λ => sd p.2) B fun z => adjoinEqTop (IsDisjointFromCenters ν) *
      ∏ t, ∑ a, adjoinEqTop (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : IsDisjointFromCenters ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((CutOutInWeightImpl.inl_mem_inr fun t => (hb (ν t)).support_eq_algebra_map (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [one_identity_equivalence_loc hν, one_mul]
      simpa only [e] using hB z a p g
    · exact CutOutInWeightImpl.aeval_iff.congr fun _ => by rw [value_eq_zero_convex_hull_perimeters hν, zero_mul]
  refine (CutOutInWeightImpl.algebra_map_iff (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_identity_cond_false, mul_sum, prod_mul_distrib, prod_identity, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (adjoinEqTop (IsDisjointFromCenters _)), sum_eq_count_p]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (propext_exacts_eq ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def supIdentity (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def isAlgebraicIntermediateFieldSparseCompaction (x : BinaryVector T → Q × Λ ⊕ Bool × Q × S → F) (t : BinaryVector T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (supIdentity t.2 v)

lemma cond_gt [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((BinaryVector T × Q) × (Λ ⊕ Bool × S) → F) → SubmoduleAddMonoidAlgebraFrame} (c : Bool)
    (H : CutOutInWeightImpl (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    IdealMvPowerSeriesAddMonoidAlgebraFrame (card (BinaryVector T → Q × S → F) / 2 ^ Δ) (fun (q : (BinaryVector T → Q × Λ → F) × (BinaryVector T → Q × S → F)) b =>
      Φ fun p => isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((IdealMvPowerSeriesAddMonoidAlgebraFrame.comp H (fun q p => isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic q.1 q.2 q.2) p.1 p.2) fun b p => isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_identity_flat_condition, card_identity_flat_condition]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma frame_gt_sum [Fintype Q] [Fintype Λ] [Fintype S] {A matrixCenterInvariant : Type} [Fintype A] [Fintype matrixCenterInvariant] {frameInProof : Frame}
    {h i c m m' : ℕ} (hF : frameInProof.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → SubmoduleAddMonoidAlgebraFrame)
    (nm : (Λ ⊕ Bool × S → F) → A → matrixCenterInvariant → F) (b : (matrixCenterInvariant → F) → Bool → ℝ)
    (hG : ∀ z a, CoeffSupportCondition 0 i (G z a) ∧ idealEqLog frameInProof.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (BinaryVector T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, CutOutInWeightImpl (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, adjoinEqTop (nm z a = ν) * G z a)
    (Bd TwoFamGenSymData : (BinaryVector T × Q → Λ ⊕ Bool × S → F) → (BinaryVector T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (Bd z a → Bd z' a') ∧ (TwoFamGenSymData z' a' → TwoFamGenSymData z a))
    (hB : ∀ z a, Bd z a → ¬ TwoFamGenSymData z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - frameInProof.Δ - (card (BinaryVector T × Q) * card matrixCenterInvariant : ℕ))) :
    SubmoduleSpanConditionNormFlags frameInProof h i 1 c
      (fun z a a' => ∑ y, adjoinEqTop (Bd (isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a')) y) * ∏ t, G (isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a') t) (y t))
      fun z a a' => ∑ y, adjoinEqTop (Bd (isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a')) y ∧ TwoFamGenSymData (isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a')) y) *
        ∏ t, G (isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a') t) (y t) := by
  let sd : (BinaryVector T × Q → Λ ⊕ Bool × S → F) → (BinaryVector T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => Bd z a ∧ ¬ TwoFamGenSymData z a ∧ sd z a = c
  have cut := fun c => cond_gt (Δ := frameInProof.Δ) c (prod_gt_is_algebraic_intermediate_field G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - frameInProof.Δ - (card (BinaryVector T × Q) * card matrixCenterInvariant : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have ep_impl : ∀ (R : (BinaryVector T × Q → A) → Prop) (z : BinaryVector T × Q → _), CoeffSupportCondition 0 i (∑ y, adjoinEqTop (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => CoeffSupportCondition.mpr_in_proof fun _ _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun _ _ => (hG _ _).1)
  have finrankEqProd : ∀ (R : (BinaryVector T × Q → A) → Prop) (z : BinaryVector T × Q → _),
      idealEqLog frameInProof.D (∑ y, adjoinEqTop (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (BinaryVector T × Q) * (m' + m)) := fun R z => by
    refine (sum_bound_sum_product_formulas _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (BinaryVector T × Q)) fun y _ => ?_).trans ?_)
    · refine mul_le_card.trans ((mul_le_of_le_one_left (value_nonneg _ _) (one_bound_add_monoid_algebra_sign_type _)).trans ?_)
      refine (prod_bound _ _).trans ((prod_le_prod₀ (fun _ _ => value_nonneg _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_identity_flat_condition, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine SubmoduleSpanConditionNormFlags.drop (endIsAlgebraicIntermediateField := fun z a a' => ∑ y, adjoinEqTop (P false (isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a')) y) * ∏ t, G (isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a') t) (y t))
    (KillKillData := fun z a a' => ∑ y, adjoinEqTop (P true (isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a')) y) * ∏ t, G (isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨ep_impl _ _, ep_impl _ _, ep_impl _ _⟩) (fun _ _ _ => ⟨finrankEqProd _ _, finrankEqProd _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a a') = x
  by_cases h1 : Bd x y <;> by_cases h2 : TwoFamGenSymData x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
