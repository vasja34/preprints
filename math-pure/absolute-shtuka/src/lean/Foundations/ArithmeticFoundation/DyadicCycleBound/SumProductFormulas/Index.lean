-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CutOutInWeight

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def submoduleIndex (w : Y → SubmoduleAddMonoidAlgebraFrame) (r : Y → X) (x : X) : SubmoduleAddMonoidAlgebraFrame := ∑ y, adjoinEqTop (x = r y) * w y

lemma submodule_in_proof_index {w : Y → SubmoduleAddMonoidAlgebraFrame} (h : ∀ y, CoeffSupportCondition lo hi (w y)) (r : Y → X) (x : X) : CoeffSupportCondition lo hi (submoduleIndex w r x) :=
  CoeffSupportCondition.mpr_in_proof fun y _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (h y)

variable [Fintype X]
lemma submodule_eq_sum (w : Y → SubmoduleAddMonoidAlgebraFrame) (r : Y → X) (G : X → SubmoduleAddMonoidAlgebraFrame) : ∑ x, submoduleIndex w r x * G x = ∑ y, w y * G (r y) := by
  simp only [submoduleIndex, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_identity_bool (r y) fun x => w y * G x

lemma submodule_le_sum_index (w : Y → SubmoduleAddMonoidAlgebraFrame) (r : Y → X) : ∑ x, idealEqLog D (submoduleIndex w r x) ≤ ∑ y, idealEqLog D (w y) := by
  refine (sum_le_sum fun x _ => sum_bound_sum_product_formulas _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Fintype.sum_eq_single (r y) fun x hx => by rw [value_eq_zero_convex_hull_perimeters hx, zero_mul, value_eq_zero_ideal_eq_log], one_identity_equivalence_loc rfl, one_mul]
end

lemma sum_le_pow_sum_product_formulas {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → SubmoduleAddMonoidAlgebraFrame} {M : A → B → SubmoduleAddMonoidAlgebraFrame}
    (hL : ∑ a, idealEqLog D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, idealEqLog D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, idealEqLog D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, idealEqLog D (L a * M a b) ≤ ∑ a, idealEqLog D (L a) * 2 ^ m := by
        refine sum_le_sum fun a _ => (sum_le_sum fun b _ => mul_le_card).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM a) (value_nonneg _ _)
    _ ≤ 2 ^ (c + m) := by
        rw [← sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hL (by positivity)

lemma sum_le_pow_index {A : Type} [Fintype A] {g m : ℕ} {f : A → SubmoduleAddMonoidAlgebraFrame} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, idealEqLog D (f a) ≤ 2 ^ m) : ∑ a, idealEqLog D (f a) ≤ 2 ^ (g + m) := by
  refine (sum_le_card_nsmul _ _ _ fun a _ => hf a).trans ?_
  rw [card_univ, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

lemma mul_le_pow_index {a b : SubmoduleAddMonoidAlgebraFrame} {c m : ℕ} (ha : idealEqLog D a ≤ 2 ^ c) (hb : idealEqLog D b ≤ 2 ^ m) :
    idealEqLog D (a * b) ≤ 2 ^ (c + m) :=
  mul_le_card.trans (pow_add (2 : ℝ) c m ▸ mul_le_mul ha hb (value_nonneg _ _) (by positivity))

lemma prod_le_pow_index {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → SubmoduleAddMonoidAlgebraFrame}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, idealEqLog D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, idealEqLog D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  calc _ = ∏ q, ∑ a, ∑ b, idealEqLog D (M q a b) := by simp only [Fintype.sum_prod_type, ← sum_identity_cond_false]
    _ ≤ ∏ _ : Q, 2 ^ m :=
        prod_le_prod₀ (fun q _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => value_nonneg _ _) fun q _ => hM q
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_identity_sum_product_formulas (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

lemma sum_identity_index (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun q => (q.1.2.1.2, q.1.2.2.2, (q.1.1, q.1.2.1.1, q.1.2.2.1), q.2),
      fun p => ((p.2.2.1.1, (p.2.2.1.2.1, p.1), (p.2.2.1.2.2, p.2.1)), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl
end

namespace IdealMvPowerSeriesAddMonoidAlgebraFrame
variable {X Y Y' J : Type} {n : ℝ}
lemma value_nonneg_labelled_tensor {T : X → Y → SubmoduleAddMonoidAlgebraFrame} (h : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) : 0 ≤ n :=
  let ⟨_, _, _, _, e, _⟩ := h; (Nat.cast_nonneg _).trans e

lemma x_eq_inr [Fintype Y'] {T : X → Y × Y' → SubmoduleAddMonoidAlgebraFrame} (h : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) : IdealMvPowerSeriesAddMonoidAlgebraFrame n fun x y => ∑ b, T x (y, b) :=
  (IdealMvPowerSeriesAddMonoidAlgebraFrame.mpr_in_proof (X' := Unit) (h.comp Prod.fst id)).congr fun x y => by simp

lemma z_x_condition {T : X → Y → SubmoduleAddMonoidAlgebraFrame} (h : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) (f : Y → SubmoduleAddMonoidAlgebraFrame) : IdealMvPowerSeriesAddMonoidAlgebraFrame n fun x y => T x y * f y :=
  (h.mul (IdealMvPowerSeriesAddMonoidAlgebraFrame.right f)).mono (mul_one n).le

lemma index [Fintype J] (A : J → X → SubmoduleAddMonoidAlgebraFrame) (B : Y → SubmoduleAddMonoidAlgebraFrame) (j : Y → J) : IdealMvPowerSeriesAddMonoidAlgebraFrame (card J) fun x y => A (j y) x * B y :=
  ⟨J, inferInstance, A, fun m y => adjoinEqTop (m = j y) * B y, le_rfl, fun x y => by
    simp only [mul_left_comm (A _ x)]
    exact (sum_identity_bool (j y) fun m => A m x * B y).symm⟩
end IdealMvPowerSeriesAddMonoidAlgebraFrame

lemma rank_bound_index {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  simp only [← Matrix.finrank_range_mulVecLin]
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.finrank_mono ?_
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _

lemma Frame.Flat.log_pos_index {frameInProof : Frame} {i i' j h : ℕ} (hF : frameInProof.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ frameInProof.H (j - 1) ≤ h ∧ h ≤ frameInProof.H j :=
  ⟨hF.1.trans e, (hF.intermediate_field_gt e e'.le le_rfl).2.1, (hF.2.2 j e e').ge⟩

lemma frame_identity_index {frameInProof : Frame} {i k h : ℕ} {w : SubmoduleAddMonoidAlgebraFrame} (hF : frameInProof.Flat i (i + k) h) (he : CoeffSupportCondition 0 i w) :
    comapBoundZeroLeOneLe frameInProof.H (i + k) w = comapBoundZeroLeOneLe frameInProof.H i w := by
  have all j (hj : j ≤ k) : comapBoundZeroLeOneLe frameInProof.H (i + j) w = comapBoundZeroLeOneLe frameInProof.H i w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hF.log_pos_index (j := i + j) (by omega) (by omega)
      rw [← ih (by omega)]
      exact add_identity_add_monoid_algebra_sign_type h1 (he.mono le_rfl (Nat.le_add_right ..)) (h2.trans h3)
  exact all k le_rfl

end
end ArithmeticProofFramework.DyadicCycleBound
