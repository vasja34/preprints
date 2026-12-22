-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CutOutInWeight

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def SubmoduleConditionConditionProductSubmodules (c : S → C) (v : S → SubmoduleAddMonoidAlgebraFrame) (n : A → C) (v' : A → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∀ k, ∑ s, adjoinEqTop (c s = k) * v s = ∑ a, adjoinEqTop (n a = k) * v' a

namespace SubmoduleConditionConditionProductSubmodules
variable {c : S → C} {v : S → SubmoduleAddMonoidAlgebraFrame} {n : A → C} {v' : A → SubmoduleAddMonoidAlgebraFrame}

private lemma pair_eq_exp_bound (G : C → SubmoduleAddMonoidAlgebraFrame) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, adjoinEqTop (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [value_eq_zero_convex_hull_perimeters hk.symm, zero_mul, mul_zero], one_identity_equivalence_loc rfl,
    one_mul]

lemma exp_bound (h : SubmoduleConditionConditionProductSubmodules c v n v') (G : C → SubmoduleAddMonoidAlgebraFrame) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [pair_eq_exp_bound G (T := univ.image c ∪ univ.image n) (by simp),
    pair_eq_exp_bound G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma product_submodules {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → SubmoduleAddMonoidAlgebraFrame} {n : J → A → C}
    {v' : J → A → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, SubmoduleConditionConditionProductSubmodules (c j) (v j) (n j) (v' j)) :
    SubmoduleConditionConditionProductSubmodules (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prod_identity, ← prod_mul_distrib]
  rw [sum_identity_cond_false fun j s => adjoinEqTop (c j s = k j) * v j s, sum_identity_cond_false fun j a => adjoinEqTop (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end SubmoduleConditionConditionProductSubmodules
end

def submoduleConditionProductSubmodules {U : Type} [Fintype U] (st : U → ThreeSymbols) (c : Bool) : ℕ := #{v | st v = some c}

def SubmoduleConditionProductSubmodules (D i : ℕ) (p : AddMonoidAlgebraData) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : SubmoduleAddMonoidAlgebraFrame) (w' : A → SubmoduleAddMonoidAlgebraFrame)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → SubmoduleAddMonoidAlgebraFrame) (I : Y → U → Prop) (g : Y → U → ThreeSymbols → SubmoduleAddMonoidAlgebraFrame),
    (∀ y, CoeffSupportCondition 0 i (L y)) ∧ ∑ y, idealEqLog D (L y) ≤ 2 ^ m ∧ (∀ y v, ConstVarSaturationData D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, adjoinEqTop (I y v) ∧
    ∀ G : (Bool → ℕ) → SubmoduleAddMonoidAlgebraFrame, ∑ y, L y * ∑ st : U → ThreeSymbols, G (submoduleConditionProductSubmodules st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma card_filter_sum_comp_gt (e : U' ≃ U) (st : U → ThreeSymbols) : submoduleConditionProductSubmodules (fun v => st (e v)) = submoduleConditionProductSubmodules st := by
  funext c
  simp only [submoduleConditionProductSubmodules, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma elim_identity_product_submodules (st : U → ThreeSymbols) : submoduleConditionProductSubmodules (Sum.elim st fun _ : U' => none) = submoduleConditionProductSubmodules st := by
  funext c
  simp only [submoduleConditionProductSubmodules, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma sum_identity_add_monoid_algebra (st : J × U → ThreeSymbols) : submoduleConditionProductSubmodules st = ∑ j, submoduleConditionProductSubmodules fun v => st (j, v) := by
  funext c
  simp only [submoduleConditionProductSubmodules, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma sum_prod_type_mul_sum_eq (L : Y → SubmoduleAddMonoidAlgebraFrame) (g : Y → U → ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) (G : (Bool → ℕ) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ y, L y * ∑ st : U → ThreeSymbols, G (submoduleConditionProductSubmodules st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → ThreeSymbols), G (submoduleConditionProductSubmodules t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace SubmoduleConditionProductSubmodules
variable {D i u m m' : ℕ} {p : AddMonoidAlgebraData} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : SubmoduleAddMonoidAlgebraFrame} {w' : A → SubmoduleAddMonoidAlgebraFrame} {n : A → Bool → ℕ}

lemma rename (h : SubmoduleConditionProductSubmodules D i p U m w w' n) (e : U' ≃ U) : SubmoduleConditionProductSubmodules D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => adjoinEqTop (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← card_filter_sum_comp_gt e, ← e.prod_comp]
    simp

lemma mv_polynomial_identity_sign_type_acc (h : SubmoduleConditionProductSubmodules D i p U m w w' n) (U' : Type) [Fintype U'] : SubmoduleConditionProductSubmodules D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => adjoinEqTop (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, ConstVarSaturationData.sum_small_gt p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [inl_eq_sum]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_identity, ← funext_iff, ← mul_assoc,
      mul_comm _ (adjoinEqTop _)]
    simp only [mul_assoc]
    rw [sum_identity_bool (fun _ => none) fun st' : U' → ThreeSymbols => G (submoduleConditionProductSubmodules (Sum.elim st st')) * ∏ v, g y v (st v),
      elim_identity_product_submodules]

lemma fin (h : SubmoduleConditionProductSubmodules D i p U m w w' n) (hu : card U ≤ u) : SubmoduleConditionProductSubmodules D i p (Fin u) m w w' n :=
  (h.mv_polynomial_identity_sign_type_acc (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma inl_mem_inr {w : J → SubmoduleAddMonoidAlgebraFrame} {w' : J → A → SubmoduleAddMonoidAlgebraFrame} {n : J → A → Bool → ℕ} (h : ∀ j, SubmoduleConditionProductSubmodules D i p U m (w j) (w' j) (n j)) :
    SubmoduleConditionProductSubmodules D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => CoeffSupportCondition.inl_mem_inr fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, idealEqLog D (L j (y j)) := sum_le_sum fun y _ => prod_bound _ _
      _ = ∏ j, ∑ y, idealEqLog D (L j y) := sum_identity_cond_false fun j y => idealEqLog D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => value_nonneg _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sum_identity_cond_false, prod_mul_distrib, Fintype.prod_prod_type]
  · have hSubmoduleConditionGt j : SubmoduleConditionConditionProductSubmodules (fun t : Y j × (U → ThreeSymbols) => submoduleConditionProductSubmodules t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (sum_prod_type_mul_sum_eq (L j) (g j) fun c => adjoinEqTop (c = k)).symm.trans (hG j fun c => adjoinEqTop (c = k))
    rw [← (SubmoduleConditionConditionProductSubmodules.product_submodules hSubmoduleConditionGt).exp_bound fun k => G (∑ j, k j), sum_prod_type_mul_sum_eq]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, sum_identity_add_monoid_algebra t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma comap_algebra_map {w : B → SubmoduleAddMonoidAlgebraFrame} {w' : B → A → SubmoduleAddMonoidAlgebraFrame} {n : B → A → Bool → ℕ} (h : ∀ b, SubmoduleConditionProductSubmodules D i p U m (w b) (w' b) (n b))
    (M : B → SubmoduleAddMonoidAlgebraFrame) (he : ∀ b, CoeffSupportCondition 0 i (M b)) (hM : ∑ b, idealEqLog D (M b) ≤ 2 ^ m') :
    SubmoduleConditionProductSubmodules D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, idealEqLog D (M y.1) * idealEqLog D (L y.1 y.2) := sum_le_sum fun y _ => mul_le_card
      _ = ∑ b, idealEqLog D (M b) * ∑ y, idealEqLog D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, idealEqLog D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (value_nonneg _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end SubmoduleConditionProductSubmodules

end
end ArithmeticProofFramework.DyadicCycleBound
