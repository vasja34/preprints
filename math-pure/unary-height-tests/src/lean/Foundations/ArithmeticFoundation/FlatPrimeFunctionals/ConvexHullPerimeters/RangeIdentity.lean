-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.IsClosedIInterProdPUnit
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ToLexIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def supIdentity (B J : Type) (R : LabelledTensor P₀) : FamIsClosedIInterData (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, FamImpl.famLabelledTensors B R.T, Sum.inl ∘ R.y⟩

structure PosMatrixSubData (F : TensorValuation P₀) (𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : LabelledTensor P₀, R.T ≠ 0 → (supIdentity B J R).Le w.1 → F.val R ≤ w.2

def valuationBoundRangeIdentity (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)) (U : FamIsClosedIInterData (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : LabelledTensor P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (supIdentity B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def rangeIdentitySumProductFormulas (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)) (U : FamIsClosedIInterData (P₀ ⊕ J) B) : ℝ := sSup (valuationBoundRangeIdentity F G 𝒲 U)

theorem t_eq_fam {V : Type} {X : V → Type} (T : FamImpl B Unit Unit V X) : T = FamImpl.famLabelledTensors B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem fam_identity_convex_hull_perimeters {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → FamImpl B Z W V X) (U : FamImpl B Z' W' V' X') : famTrans (∑ i ∈ s, T i) U = ∑ i ∈ s, famTrans (T i) U := by
  funext z w x; simp only [famTrans, single_identity_comap_submodule, Finset.sum_apply, sum_mul]

theorem fam_identity_range_identity {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : FamImpl B Z W V X)
    (U : FamImpl B Z' W' V' X') : famTrans (S + T) U = famTrans S U + famTrans T U := by
  funext z w x; simp only [famTrans, single_identity_comap_submodule, Pi.add_apply, add_mul]

variable {F : TensorValuation P₀} {𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (hG0Impl : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (defaultRangeIdentity : PosMatrixSubData F 𝒲)

theorem range_identity_nonneg (U : FamIsClosedIInterData (P₀ ⊕ J) B) : 0 ≤ rangeIdentitySumProductFormulas F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem pow_bound_in_proof_convex_hull_perimeters {U : FamIsClosedIInterData (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : LabelledTensor P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (supIdentity B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : rangeIdentitySumProductFormulas F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ hG0Impl hG defaultRangeIdentity

theorem bdd_above_valuation_bound (U : FamIsClosedIInterData (P₀ ⊕ J) B) : BddAbove (valuationBoundRangeIdentity F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : ZXCondition (FamImpl.famLabelledTensors B R.T) (Sum.inl ∘ R.y) (famTrans U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [t_eq_eval_identity U.T, fam_identity_convex_hull_perimeters] at H'
  obtain ⟨S, hS, H'⟩ := H'.mul_eq_support_trans
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.infinite_place_le_log_height (fun i => S i default default) R.y (s := w.2) (fun i hi => defaultRangeIdentity.bound w hw
    (labelledTensor (S i default default) R.y) hi (FamIsClosedIInterData.Le.trans (T := U.existsEncArr (evalIdentityPostNode i _) * w.1) (by
      have := H' i
      rwa [t_eq_fam (S i)] at this) (((U.eval_identity_is_closed_i_inter_prod_p_unit i _).z_x_condition _).trans w.1.z_x_condition_linarith))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hG0Impl]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem exp_le_range_identity_range_identity {U : FamIsClosedIInterData (P₀ ⊕ J) B} (R : LabelledTensor P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (supIdentity B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ rangeIdentitySumProductFormulas F G 𝒲 U :=
  le_csSup (bdd_above_valuation_bound p₀ hG0Impl hG defaultRangeIdentity U) ⟨R, w, hw, h0, H, rfl⟩

theorem range_identity_convex_hull_perimeters : MonoFamIsClosedIInterData (rangeIdentitySumProductFormulas F G 𝒲) where
  nonneg := range_identity_nonneg
  mono S T h := pow_bound_in_proof_convex_hull_perimeters (range_identity_nonneg T) fun R w hw h0 H => exp_le_range_identity_range_identity p₀ hG0Impl hG defaultRangeIdentity R hw h0 (H.trans (h.z_x_condition _))
  add S T T' := by
    refine pow_bound_in_proof_convex_hull_perimeters (add_nonneg (range_identity_nonneg _) (range_identity_nonneg _)) fun R w hw h0 H => ?_
    have H' : ZXCondition (FamImpl.famLabelledTensors B R.T) (Sum.inl ∘ R.y) (famTrans (T + T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [fam_identity_range_identity] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.s_eq_zx_condition
    rw [t_eq_fam R₁] at H₁
    rw [t_eq_fam R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => exp_le_range_identity_range_identity p₀ hG0Impl hG defaultRangeIdentity (U := S.existsEncArr T) (labelledTensor (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => exp_le_range_identity_range_identity p₀ hG0Impl hG defaultRangeIdentity (U := S.existsEncArr T') (labelledTensor (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (labelledTensor (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (labelledTensor T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (range_identity_nonneg _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (range_identity_nonneg _)
    have := mul_le_mul_of_nonneg_right (F.exp_bound_trans _ _ R.y (hG _ _) hG0Impl h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem range_identity_eq_one : rangeIdentitySumProductFormulas F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (pow_bound_in_proof_convex_hull_perimeters zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [defaultRangeIdentity.bound w hw R h0 (H.trans w.1.z_x_condition_linarith)]) hG0Impl.le
  · obtain ⟨w, hw, h0, hs⟩ := defaultRangeIdentity.one
    have H := (FamIsClosedIInterData.log_bound_is_closed_i_inter_prod_p_unit h0).trans w.1.z_x_condition_fam_is_closed_i_inter_data
    refine le_trans ?_ (exp_le_range_identity_range_identity p₀ hG0Impl hG defaultRangeIdentity (labelledTensor (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (ZXCondition.trans
        (ZXCondition.z_x_condition_y (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.value_nonneg_labelled_tensor _) hG0Impl.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) hG0Impl.le))

theorem range_identity_le_exp_range_identity (A : LabelledTensor P₀) (U : FamIsClosedIInterData (P₀ ⊕ J) B) :
    rangeIdentitySumProductFormulas F G 𝒲 (supIdentity B J A * U) ≤ Real.exp (F.val A / G) * rangeIdentitySumProductFormulas F G 𝒲 U := by
  refine pow_bound_in_proof_convex_hull_perimeters (mul_nonneg (Real.exp_pos _).le (range_identity_nonneg _)) fun R w hw h0 H => ?_
  obtain ⟨R', h0Impl, H', hle⟩ := z_x_condition_distinct F p₀ (H.trans (FamIsClosedIInterData.equiv_prod_assoc ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_range_identity_range_identity p₀ hG0Impl hG defaultRangeIdentity (labelledTensor R' _) hw h0Impl H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle hG0Impl.le)) (Real.exp_pos _).le

theorem exp_le_range_identity (A : LabelledTensor P₀) (hA : A.T ≠ 0) (U : FamIsClosedIInterData (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * rangeIdentitySumProductFormulas F G 𝒲 U ≤ rangeIdentitySumProductFormulas F G 𝒲 (supIdentity B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine pow_bound_in_proof_convex_hull_perimeters (div_nonneg (range_identity_nonneg _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (supIdentity B J (labelledTensor (single_identity_comap_submodule A.T R.T) (Sum.elim A.y R.y))).Le (supIdentity B J A * supIdentity B J R) :=
    ZXCondition.z_x_condition_y (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := exp_le_range_identity_range_identity p₀ hG0Impl hG defaultRangeIdentity _ hw (single_identity_ne_zero hA h0) (H'.trans ((H.pivot_in_proof _).trans (FamIsClosedIInterData.z_x_condition_is_closed_i_inter_prod_p_unit ..)))
  rwa [polynomial_identity_to_lex_identity F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem range_identity_le_exp {w} (hw : w ∈ 𝒲) (U : FamIsClosedIInterData (P₀ ⊕ J) B) :
    rangeIdentitySumProductFormulas F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * rangeIdentitySumProductFormulas F G 𝒲 U := by
  refine pow_bound_in_proof_convex_hull_perimeters (mul_nonneg (Real.exp_pos _).le (range_identity_nonneg _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := defaultRangeIdentity.mul w hw w' hw'
  have := exp_le_range_identity_range_identity p₀ hG0Impl hG defaultRangeIdentity R hw'' h0
    (H.trans ((FamIsClosedIInterData.equiv_prod_assoc ..).trans ((FamIsClosedIInterData.act_in_proof_is_closed_i_inter_prod_p_unit ..).trans (H'.pivot_in_proof U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hG0Impl.le))
    (Real.exp_pos _).le

theorem intermediate_field_eq_algebra_map : ∃ ψ : FamNodeData (P₀ ⊕ J) B G, ψ.StrictDerivationCondition F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := range_identity_convex_hull_perimeters p₀ hG0Impl hG defaultRangeIdentity
  have h1 : ∀ U, rangeIdentitySumProductFormulas F G 𝒲 (1 * U) = rangeIdentitySumProductFormulas F G 𝒲 U := fun U => hm.congr U.z_x_condition_linarith U.z_x_condition_fam_is_closed_i_inter_data
  let R : Set (ℝ × FamIsClosedIInterData (P₀ ⊕ J) B × ℝ × FamIsClosedIInterData (P₀ ⊕ J) B) := {r |
    (∃ A : LabelledTensor P₀, r = (1, supIdentity B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : LabelledTensor P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, supIdentity B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, idealIdentity⟩ := (cone_gt_size.aeval_eq_range R).fin_inf (f := rangeIdentitySumProductFormulas F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [range_identity_le_exp_range_identity p₀ hG0Impl hG defaultRangeIdentity A U, exp_le_range_identity p₀ hG0Impl hG defaultRangeIdentity A hA U, range_identity_le_exp p₀ hG0Impl hG defaultRangeIdentity hw U]⟩
    (range_identity_eq_one p₀ hG0Impl hG defaultRangeIdentity)
  obtain ⟨ψ, hψ⟩ := log_identity_is_closed_i_inter_prod_p_unit hG0Impl hg g1 idealIdentity
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, value_eq_zero_trans, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨labelledTensor T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨labelledTensor T y, h0, rfl⟩)) 1
    simp only [idealIdentity, g1, one_mul, mul_one] at a b
    refine (hψ (supIdentity B J (labelledTensor T y)) (fam_iff.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ hG0Impl.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [idealIdentity, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ MonoFamIsClosedIInterData.mono hg _ _ (FamIsClosedIInterData.log_bound_is_closed_i_inter_prod_p_unit h0))
    rw [hψ _ h0, ← le_div_iff₀' hG0Impl, Real.log_le_iff_le_exp hp]
    exact a

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
