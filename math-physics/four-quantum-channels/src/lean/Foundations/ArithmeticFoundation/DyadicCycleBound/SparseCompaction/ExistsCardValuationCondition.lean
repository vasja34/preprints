-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.BoxEmpty
public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ArithmeticAction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

lemma card_gt_exists_card_valuation_condition {T s : ℕ} {ι B : Type} [Fintype B] {p : (BinaryVector T → ι ⊕ B → F) → Prop} {q : (BinaryVector T → ι → F) → Prop}
    (h : SubalgebraVal s fun x => adjoinEqTop (p x)) (f : (BinaryVector T → ι → F) → BinaryVector T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : SubalgebraVal (card B + s) fun x => adjoinEqTop (q x) :=
  submodule_arg (elim_gt_arg_tag h) le_rfl fun x => (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.sum_eq_count_p _ (e x)).symm

lemma mul_gt_exists_card_valuation_condition {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} {g : (BinaryVector T → κ → F) → SubmoduleAddMonoidAlgebraFrame}
    {P : (BinaryVector T → ι → F) → Prop} (U : (BinaryVector T → ι → F) → BinaryVector T → A → F) (hA : card A ≤ a)
    (hL : ArgCondition s 0 fun x : BinaryVector T → ι ⊕ A → F =>
      adjoinEqTop (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, CompCondition (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    SubmoduleCardConditionBoxEmpty s 0 a (fun x => adjoinEqTop (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => SignTypeExactsCondition.adjoin_eq_top _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, submodule_eq_mul, mul_assoc, ← mul_sum]
  rw [sum_identity_bool (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h : P x
  · rw [e x h]
  · rw [value_eq_zero_convex_hull_perimeters h, zero_mul, zero_mul]

lemma pow_bound_in_proof_exists_card_valuation_condition {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = P * a * (t + k + 1) := ⟨_, rfl⟩
  have u1 : a * (t + 1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0 : 0 < a * (t + 1) := by positivity
  have h1 : n * (2 + t) ≤ 2 * c * (j + 1) * u :=
    (Nat.mul_le_mul hn (show 2 + t ≤ 2 * (t + k + 1) by omega)).trans_eq (by rw [hu]; ring)
  have h2 : u ≤ (j + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : n * (2 + t) + T + 1 ≤ (2 * c + 2) * ((j + 1) * u) := by linarith
  have primrecGtPair : ∀ e ≤ 4, (j + 1) ^ e ≤ (j + 1) ^ 4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4 : q * (1 + n * (2 + t)) ≤ W * ((j + 1) ^ 4 * ((2 * c + 2) * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5 : q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) ≤ W * (c * ((j + 1) ^ 4 * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j + 1) * u) (primrecGtPair 1 (by omega)))))
  have h6Impl := Nat.mul_le_mul_left (d * (j + 1) ^ 4 * W) h3
  rw [show (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) =
    (d + 1) * (3 * c + 2) * (W * ((j + 1) ^ 4 * ((j + 1) * u))) by rw [hu]; ring]
  have : 0 ≤ d * c * (W * ((j + 1) ^ 4 * ((j + 1) * u))) := Nat.zero_le _
  linarith

lemma exists_card_valuation_condition : ∃ c, ∀ (T W a j k κ : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card submoduleSubmonoidEnd + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (ValuationCondition : (BinaryVector T × Q × J → F) → Prop)
      (Z : (BinaryVector T → Q × J × SnocLast submoduleSubmonoidEnd Kv → F) → BinaryVector T → Q₁ × J₁ × SnocLast submoduleSubmonoidEnd Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → ValuationCondition S) ∧
      (∀ x, ValuationCondition (fun p => x p.1 (p.2.1, p.2.2, arithmeticActionImpl)) → submoduleSparseCompaction (Z x) =
        ∏ g, ∏ q, if MvPolynomialSubringCondition a κ (wt fun i => x g (q, i, arithmeticActionImpl)) then prImpl fun p => x g (q, p) else 1) ∧
      SubalgebraVal (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1))
        fun x : BinaryVector T → Q × J × SnocLast submoduleSubmonoidEnd Kv ⊕ Q₁ × J₁ × SnocLast submoduleSubmonoidEnd Kv → F =>
          adjoinEqTop (ValuationCondition (fun p => x p.1 (.inl (p.2.1, p.2.2, arithmeticActionImpl))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := submodule_identity_arithmetic_action
  obtain ⟨d, D⟩ := valuation_condition_gt
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, y1_impl, y2, hRLeY⟩ := H a j k κ J submoduleSubmonoidEnd Kv hJImpl hk a0 hκ
  obtain ⟨Q₁, _, TwoFamGenSymData, ν, d1, d2, d3, mul_le_pow⟩ := D T W j κ Q (J₁ × SnocLast submoduleSubmonoidEnd Kv) hQ hκ hW hW'
  let fl : (BinaryVector T × Q × J → F) → BinaryVector T × Q → F := fun S p => adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => S (p.1, p.2, i)))
  let fx : (BinaryVector T → Q × J × SnocLast submoduleSubmonoidEnd Kv → F) → BinaryVector T × Q → F := fun x => fl fun p => x p.1 (p.2.1, p.2.2, arithmeticActionImpl)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => TwoFamGenSymData (fl S),
    fun x g p => existsMatrixFull (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), y1_impl.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact pow_le_mul_act_find a0 (by simpa [mul_comm] using hQ) S h
  · rw [submoduleSparseCompaction, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (prod_identity_arithmetic_action (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) prImpl (one_identity_sparse_compaction fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q : MvPolynomialSubringCondition a κ (wt fun i => x r.1 (r.2, i, arithmeticActionImpl))
    · rw [ite_eq_left q, ite_eq_left (one_identity_equivalence_loc q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (p_iff.1 o)]
  refine matrix_in_proof_add_bound.mono (card_gt_exists_card_valuation_condition (B := Q × (Unit ⊕ J₁ × SnocLast submoduleSubmonoidEnd Kv)) (submodule_arg (matrix_identity_arg_tag (matrix_in_proof_add_bound.loc (submodule_gt fun q : Q =>
    submodule_gt_ring hRLeY (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (arg_rel_gt (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) mul_le_pow ?_)) le_rfl
      fun x => by rw [prod_identity, mul_identity_tactic_sign_type])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .exists_arithmetic_abelian_heights _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e : card (SnocLast submoduleSubmonoidEnd Kv) = 2 + (card submoduleSubmonoidEnd + card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit),           Fintype.card_unit]
    exact pow_bound_in_proof_exists_card_valuation_condition hQ (y1_impl.trans (by gcongr)) hT a0 (Nat.two_pow_pos      j)

end
end ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
