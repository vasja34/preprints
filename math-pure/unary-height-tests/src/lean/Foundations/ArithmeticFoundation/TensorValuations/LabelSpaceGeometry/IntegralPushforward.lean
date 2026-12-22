-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.YSub

@[expose] public section

open Finset

namespace ArithmeticProofFramework.SubIntegralTheory.IndepCondition
open SpaceAnalyticAtCondition

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : IndepCondition P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def IntegralPushCondition (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ MemExpCondition D.O (tensorKroneckerProduct (push Sum.inl B) U) T ∧ D.IntegralCondition T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem IntegralPushCondition.mono (h : D.IntegralPushCondition U r) (hr : r ≤ r') : D.IntegralPushCondition U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.value_pos_y_sub B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem IntegralPushCondition.value_nonneg_labelled_tensor (h : D.IntegralPushCondition U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.value_nonneg_labelled_tensor (D.value_pos_y_sub B)

variable [Nonempty P]

theorem IntegralPushCondition.finrank_bound {W : (∀ v, Y' v) → ℚ} (h : D.IntegralPushCondition U r) (hW : IsRationalTensorRestriction W U) : D.IntegralPushCondition W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.inl_le_rfl_isomorphic hT.valuation_le_mul ((IsRationalTensorRestriction.refl_impl _).kronecker_map_eq_trace hW), hT⟩

theorem exists_integral {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ IsRationalTensorRestriction T T' ∧ IsRationalTensorRestriction T' T := by
  obtain ⟨q, hq, hT⟩ := c_ne_nat_abs T
  have := IsRationalTensorRestriction.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, IsRationalTensorRestriction.smul _ T⟩

theorem IntegralPushCondition.self (U : (∀ v, Y v) → ℚ) : D.IntegralPushCondition U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := exists_integral U
  refine ⟨fun _ => Unit, inferInstance, equalityTensor univ, Y, inferInstance, T, integral_in_proof_of_isomorphic _, ne_iff_arbitrary _,
    MemExpCondition.z_x_condition_trans hT (IsRationalTensorRestriction.trans ?_ h₁), (IntegralCondition.self hT).mono ?_⟩
  · exact IsRationalTensorRestriction.sub' (fun _ => Prod.snd) fun x => by simp [tensorKroneckerProduct, push, equalityTensor]
  · rw [φ, D.F.mv_polynomial_identity]
    simpa using D.eq_or_ne_trans_le_le h₂

theorem IntegralPushCondition.add (h : D.IntegralPushCondition U r) (h' : D.IntegralPushCondition U' r') : D.IntegralPushCondition (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.value_nonneg_labelled_tensor)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.value_nonneg_labelled_tensor)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h0Impl, hle', hT'⟩ := h'
  have hNeInProof : T ≠ 0 := fun e => value_ne_zero_of_isomorphic (push_ne_zero h0 _) hU (s_eq_zero (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => value_ne_zero_of_isomorphic (push_ne_zero h0Impl _) hU' (s_eq_zero (e ▸ hle'))
  have p₁ := hT.kronecker_map_eq_trace (hB'.push Sum.inl)
  have p₂ := hT'.kronecker_map_eq_trace (hB.push Sum.inl)
  have l₁ : MemExpCondition D.O (tensorKroneckerProduct (push Sum.inl (tensorKroneckerProduct B B')) U) (tensorKroneckerProduct T (push Sum.inl B')) :=
    (hle.kronecker_map_eq_trace _ (hB'.push _)).inl_le_rfl_isomorphic p₁.valuation_le_mul <| IsRationalTensorRestriction.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : MemExpCondition D.O (tensorKroneckerProduct (push Sum.inl (tensorKroneckerProduct B B')) U') (tensorKroneckerProduct T' (push Sum.inl B)) :=
    (hle'.kronecker_map_eq_trace _ (hB.push _)).inl_le_rfl_isomorphic p₂.valuation_le_mul <| IsRationalTensorRestriction.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [tensorKroneckerProduct, push]; ring
  obtain ⟨R, hR, powBoundIntegralPushforward⟩ := p₁.exists_integral_condition p₂ (value_ne_zero_of_isomorphic hNeInProof (push_ne_zero h0Impl _)) (value_ne_zero_of_isomorphic hne' (push_ne_zero h0 _)) l₁ l₂
  refine ⟨_, inferInstance, tensorKroneckerProduct B B', _, inferInstance, R, hB.kronecker_map_eq_trace hB', value_ne_zero_of_isomorphic h0 h0Impl, ?_, powBoundIntegralPushforward.mono (le_of_eq ?_)⟩
  · rwa [show tensorKroneckerProduct (push Sum.inl (tensorKroneckerProduct B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.push_identity_y_sub h0, D.push_identity_y_sub h0Impl, D.mul_identity_y_sub h0 h0Impl]
    ring

theorem IntegralPushCondition.exists_integral_finrank_bound (h : D.IntegralPushCondition U r) (W : (∀ v, Y' v) → ℚ) : D.IntegralPushCondition (tensorKroneckerProduct W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := exists_integral W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.kronecker_map_eq_trace hW
  refine IntegralPushCondition.finrank_bound (U := tensorKroneckerProduct W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.kronecker_map_eq_trace _ hW).inl_le_rfl_isomorphic p.valuation_le_mul ?_, p.mono ?_⟩ (h₁.kronecker_map_eq_trace (IsRationalTensorRestriction.refl_impl U))
  · exact IsRationalTensorRestriction.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [tensorKroneckerProduct]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.eq_or_ne_trans_le_le h₂) hT.value_nonneg_labelled_tensor
      _ = _ := by ring

theorem IntegralPushCondition.h_t_exists_integral {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.IntegralPushCondition (tensorKroneckerProduct (push Sum.inl T) U) r) :
    D.IntegralPushCondition U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := exists_integral T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.finrank_bound ((h₂.push Sum.inl).kronecker_map_eq_trace (IsRationalTensorRestriction.refl_impl U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.finrank_bound h₂ id) (D.F.finrank_bound h₁ id)]
  refine ⟨_, inferInstance, tensorKroneckerProduct B T', Y₁, _, R, hB.kronecker_map_eq_trace hT', value_ne_zero_of_isomorphic hB0 (h₁.lam_ne_zero h0),
    hle.inl_le_rfl_isomorphic hR.valuation_le_mul ?_, hR.mono (le_of_eq ?_)⟩
  · exact IsRationalTensorRestriction.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.mul_identity_y_sub hB0 (h₁.lam_ne_zero h0), hφ]
    field_simp [(D.value_pos_y_sub T).ne']

theorem IntegralPushCondition.h_u_exists_integral {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : MemExpCondition D.O S T) (h : D.IntegralPushCondition (tensorKroneckerProduct T U) r) :
    D.IntegralPushCondition (tensorKroneckerProduct S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := exists_integral U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.finrank_bound ((IsRationalTensorRestriction.refl_impl T).kronecker_map_eq_trace h₂)
  refine IntegralPushCondition.finrank_bound (U := tensorKroneckerProduct S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((IsRationalTensorRestriction.refl_impl S).kronecker_map_eq_trace h₁)
  have step := (hST.kronecker_map_eq_trace _ ((hB.push Sum.inl).kronecker_map_eq_trace hU')).trans hR.valuation_le_mul (hle.inl_le_rfl_isomorphic hR.valuation_le_mul
    (IsRationalTensorRestriction.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.inl_le_rfl_isomorphic hR.valuation_le_mul (IsRationalTensorRestriction.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)

theorem IntegralPushCondition.log_bound_is_closed_i_inter_prod_p_unit (h : D.IntegralPushCondition (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.inl_le_rfl_isomorphic hT.valuation_le_mul (IsRationalTensorRestriction.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.value_pos_y_sub B)).1 this

variable (D)

noncomputable def ν (U : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ (P ⊕ Z)) : ℝ := sInf {r | D.IntegralPushCondition U.f r}

variable {D} {A A' : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem dim_bound_integral_pushforward (h : D.IntegralPushCondition A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => IntegralPushCondition.value_nonneg_labelled_tensor h⟩ h

theorem r_bound_integral_pushforward (h : ∀ r', D.IntegralPushCondition A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, IntegralPushCondition.self A.f⟩ h

theorem mul_bound_in_proof_integral_pushforward {c : ℝ} (hc : 0 < c) (h : ∀ r, D.IntegralPushCondition A.f r → D.IntegralPushCondition A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact r_bound_integral_pushforward fun r hr => (div_le_iff₀' hc).2 (dim_bound_integral_pushforward (h r hr))

theorem mono_r_bound : MulUnusedSectionVarsTheory.ProjectiveVarietiesConditionSubIsClosedIInter D.ν where
  mono S T h := r_bound_integral_pushforward fun _ hr => dim_bound_integral_pushforward (hr.finrank_bound h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine r_bound_integral_pushforward fun r hr => ?_
    rw [sub_le_comm]
    exact r_bound_integral_pushforward fun r' hr' => sub_le_iff_le_add'.2 (dim_bound_integral_pushforward (hr.add hr'))
  zero X _ := le_antisymm ((dim_bound_integral_pushforward (IntegralPushCondition.self _)).trans_eq D.valuation_le_gam) (r_bound_integral_pushforward fun _ h => h.value_nonneg_labelled_tensor)

theorem one_identity_integral_pushforward : D.ν 1 = 1 := by
  refine le_antisymm ((dim_bound_integral_pushforward (IntegralPushCondition.self _)).trans_eq ?_) (r_bound_integral_pushforward fun _ h => h.log_bound_is_closed_i_inter_prod_p_unit)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.exp_identity_y_sub h1).trans (by rw [value_eq_zero_comap_comap_submodule_inl_to_right_data, zero_div, Real.exp_zero])

end ArithmeticProofFramework.SubIntegralTheory.IndepCondition
