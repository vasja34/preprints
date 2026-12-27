-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.FinrankBoundIffToSubring
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.SubProtected

@[expose] public section

open Finset

namespace ArithmeticProofFramework.OrderDual

open MulUnusedSectionVarsTheory (Cone DerivationConstLinOrdCases matrixSubIsClosedIInter ProjectiveVarietiesConditionSubIsClosedIInter SubmoduleAddSubmonoid cone_card)

theorem mul_identity_module {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.valuationLePow _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.mv_polynomial_iff_hyperfilter {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.mpr_in_proof p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have existsSmall := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have hENNRealGt : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have hOneBoundModule := mul_le_mul_of_nonneg_left hENNRealGt (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : MemConstMaxMaxData}

noncomputable def ν (O : MemConstMaxMaxData) (B : (∀ v, Y v) → ℚ) (U : DerivationConstLinOrdCases ℚ V) : ℝ :=
  (sInf {J : ℕ | MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem dim_bound_integral_pushforward {U : DerivationConstLinOrdCases ℚ V} {J : ℕ} (h : MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem exists_univ_s_inf_mem (hB : Integral B) (h0 : B ≠ 0) (U : DerivationConstLinOrdCases ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B)})
    ⟨_, MemExpCondition.z_x_condition_trans ((integral_in_proof_of_isomorphic _).kronecker_map_eq_trace hB) (SpaceAnalyticAtCondition.MvPolynomialSubmoduleSubgroupData.card U.f h0)⟩⟩

theorem mono_r_bound (hB : Integral B) (h0 : B ≠ 0) : ProjectiveVarietiesConditionSubIsClosedIInter (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := exists_univ_s_inf_mem (O := O) hB h0 U
    exact e ▸ dim_bound_integral_pushforward (hU.inl_le_rfl_isomorphic ((integral_in_proof_of_isomorphic _).kronecker_map_eq_trace hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := exists_univ_s_inf_mem (O := O) hB h0 (matrixSubIsClosedIInter F)
    obtain ⟨J', e', hG⟩ := exists_univ_s_inf_mem (O := O) hB h0 (matrixSubIsClosedIInter G)
    rw [e, e', ← Nat.cast_add]
    exact dim_bound_integral_pushforward (exists_integral_condition hB h0 hF hG)
  zero A _ := le_antisymm
    ((dim_bound_integral_pushforward (J := 0) (MemExpCondition.z_x_condition_trans ((integral_in_proof_of_isomorphic _).kronecker_map_eq_trace hB) (long_map _).finrank_bound)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem back_smul {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : MemExpCondition O S T) (h' : MemExpCondition O (tensorKroneckerProduct T U) B) : MemExpCondition O (tensorKroneckerProduct S U) B := by
  obtain ⟨q, hq, hU⟩ := c_ne_nat_abs U
  have back := IsRationalTensorRestriction.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.kronecker_map_eq_trace _ hU).trans hB (h'.inl_le_rfl_isomorphic hB ((IsRationalTensorRestriction.refl_impl T).kronecker_map_eq_trace (IsRationalTensorRestriction.smul _ U)))).inl_le_rfl_isomorphic hB ((IsRationalTensorRestriction.refl_impl S).kronecker_map_eq_trace back)

def orderDualModule (O : MemConstMaxMaxData) (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × DerivationConstLinOrdCases ℚ V × ℝ × DerivationConstLinOrdCases ℚ V) :=
  {r | ∃ S T : DerivationConstLinOrdCases ℚ V, MemExpCondition O S.f T.f ∧ r = (1, S, 1, T)}

theorem mul_bound_in_proof_module (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ orderDualModule O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := exists_univ_s_inf_mem (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact dim_bound_integral_pushforward (back_smul ((integral_in_proof_of_isomorphic _).kronecker_map_eq_trace hB) h hU)

theorem matrix_bound_module {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : DerivationConstLinOrdCases ℚ V) :
    ν O (tensorPower (m + 1) T) (matrixSubIsClosedIInter (tensorPower (m + 1) S) * (matrixSubIsClosedIInter T * W)) ≤ ν O (tensorPower m T) (matrixSubIsClosedIInter (tensorPower m S) * (matrixSubIsClosedIInter S * W)) := by
  obtain ⟨J, e, h⟩ := exists_univ_s_inf_mem (O := O) (hT.finrank_eq_submodule m) (value_ne_zero_node_gt_add h0 m) (matrixSubIsClosedIInter (tensorPower m S) * (matrixSubIsClosedIInter S * W))
  have hint := (integral_in_proof_of_isomorphic (A := Fin J) univ).kronecker_map_eq_trace (hT.finrank_eq_submodule (m + 1))
  rw [e]
  refine dim_bound_integral_pushforward (((h.kronecker_map_eq_trace T hT).z_x_condition_protected_integral hint ?_).inl_le_rfl_isomorphic hint ?_)
  · exact (of_isomorphic_equiv_finrank_bound ..).1.finrank_bound.trans ((IsRationalTensorRestriction.refl_impl _).kronecker_map_eq_trace
      (((IsRationalTensorRestriction.refl_impl _).kronecker_map_eq_trace (single_identity_of_isomorphic T).2.finrank_bound).trans (single_eq_mul T m 1).2.finrank_bound))
  · refine IsRationalTensorRestriction.sub' (S := tensorKroneckerProduct (tensorPower (m + 1) S) (tensorKroneckerProduct T W.f)) (T := tensorKroneckerProduct (tensorKroneckerProduct (tensorPower m S) (tensorKroneckerProduct S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [tensorKroneckerProduct, tensorPower, Fin.prod_univ_succ, Fin.tail]
    ring

theorem exists_exp_matrix {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬MemExpCondition O S T) :
    ∃ φ : DerivationConstLinOrdCases ℚ V → ℝ, SubmoduleAddSubmonoid φ ∧ φ (matrixSubIsClosedIInter T) < φ (matrixSubIsClosedIInter S) ∧ ∀ S' T' : DerivationConstLinOrdCases ℚ V, MemExpCondition O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, hfarImpl⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬MemExpCondition O (tensorPower m S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower m T)) := by
    by_contra! hcon
    exact h (MemExpCondition.univ_value_nonneg hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => mono_r_bound (O := O) (hT.finrank_eq_submodule m) (value_ne_zero_node_gt_add h0 m)
  have hC := (cone_card (K := ℚ) (V := V)).aeval_eq_range (orderDualModule O V)
  obtain ⟨f, hf, f1, hR⟩ := mul_identity_module hC (matrixSubIsClosedIInter S) (matrixSubIsClosedIInter T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (tensorPower m T) (matrixSubIsClosedIInter (tensorPower m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, mul_bound_in_proof_module (hT.finrank_eq_submodule m) (value_ne_zero_node_gt_add h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, hJImpl⟩ := exists_univ_s_inf_mem (O := O) (hT.finrank_eq_submodule (m + 1)) (value_ne_zero_node_gt_add h0 _) (matrixSubIsClosedIInter (tensorPower (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, cone_card.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => hfarImpl _ J m.succ_pos hc hJImpl)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (matrix_bound_module S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := ProjectiveVarietiesConditionSubIsClosedIInter.aeval_identity_sub_is_closed_i_inter hf.1 f1 (insert (Real.exp η, matrixSubIsClosedIInter T, 1, matrixSubIsClosedIInter S) (orderDualModule O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.log_bound_is_closed_i_inter_prod_p_unit T t ht
  have h2 : Real.exp η * φ (matrixSubIsClosedIInter T) ≤ 1 * φ (matrixSubIsClosedIInter S) := H _ (.inl rfl)
  nlinarith

theorem log_identity_matrix {φ : DerivationConstLinOrdCases ℚ V → ℝ} (hφ : SubmoduleAddSubmonoid φ) (hmodImpl : ∀ S T : DerivationConstLinOrdCases ℚ V, MemExpCondition O S.f T.f → φ S ≤ φ T) :
    ∃ F : TensorValuation V, F.DistLeAdd O ∧ ∀ x : LabelledTensor V, F.val x = Real.log (φ (matrixSubIsClosedIInter (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := TensorValuation.log_identity_comap_submodule hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.const S y fun v => isEmptyElim v, F.const T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.log_bound_is_closed_i_inter_prod_p_unit _ t ht)) (hmodImpl _ _ (h.push y))

theorem h0_push {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.DistLeAdd O → F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) : MemExpCondition O S T := by
  by_contra hcon
  have h0Impl := push_ne_zero h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, hmodImpl⟩ := exists_exp_matrix (O := O) (S := push id S) (hT.push id) h0Impl fun H =>
    hcon ((H.z_x_condition_protected_integral hT (SpaceAnalyticAtCondition.push_in_proof_label_space_geometry T)).inl_le_rfl_isomorphic hT (SpaceAnalyticAtCondition.push_in_proof_sub_protected S))
  obtain ⟨F, hF, hvalImpl⟩ := log_identity_matrix hφ hmodImpl
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0Impl
  have hle := h F hF
  rw [hvalImpl, hvalImpl] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.log_bound_is_closed_i_inter_prod_p_unit _ t ht)) hlt))

end ArithmeticProofFramework.OrderDual
