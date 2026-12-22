-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.IntegralPushforward

@[expose] public section

open Finset

namespace ArithmeticProofFramework.SubIntegralTheory.IndepCondition
open SpaceAnalyticAtCondition MulUnusedSectionVarsTheory

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : IndepCondition P Z Ω)

theorem exists_exp_matrix : ∃ ψ : DerivationConstLinOrdCases ℚ (P ⊕ Z) → ℝ, SubmoduleAddSubmonoid ψ ∧ (∀ W : DerivationConstLinOrdCases ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : LabelledTensor P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (matrixSubIsClosedIInter (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : DerivationConstLinOrdCases ℚ (P ⊕ Z), MemExpCondition D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : DerivationConstLinOrdCases ℚ (P ⊕ Z), ArithmeticProofFramework.IsRationalTensorRestriction U.f (1 * U).f := fun U =>
    ArithmeticProofFramework.IsRationalTensorRestriction.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : DerivationConstLinOrdCases ℚ (P ⊕ Z), ArithmeticProofFramework.IsRationalTensorRestriction (1 * U).f U.f := fun U =>
    ArithmeticProofFramework.IsRationalTensorRestriction.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (mono_r_bound (D := D)).aeval_identity_sub_is_closed_i_inter one_identity_integral_pushforward
    {r | (∃ W : DerivationConstLinOrdCases ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : LabelledTensor P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, matrixSubIsClosedIInter (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : DerivationConstLinOrdCases ℚ (P ⊕ Z), MemExpCondition D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact mul_bound_in_proof_integral_pushforward (D.exp_identity_y_sub hW ▸ Real.exp_pos _) fun r hr => (hr.finrank_bound (drop U)).exists_integral_finrank_bound W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : ArithmeticProofFramework.IsRationalTensorRestriction (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          ArithmeticProofFramework.IsRationalTensorRestriction.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.value_pos_y_sub _)]
        exact mul_bound_in_proof_integral_pushforward (inv_pos.2 (D.value_pos_y_sub _)) fun r hr =>
          ((hr.finrank_bound (move.kronecker_map_eq_trace (ArithmeticProofFramework.IsRationalTensorRestriction.refl_impl U.f))).h_t_exists_integral (push_ne_zero hx _)).finrank_bound (pad U)
      · exact r_bound_integral_pushforward fun r hr => dim_bound_integral_pushforward (IntegralPushCondition.h_u_exists_integral h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem comap_submodule_identity_comap_comap_submodule_inl_to_right_data : ∃ G : TensorValuation (P ⊕ Z), G.DistLeAdd D.O ∧ G.comapSubmodule Sum.inl = D.F ∧ ∀ x, G.val x ≤ eNNRealLeBall D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, hmodImpl⟩ := D.exists_exp_matrix
  obtain ⟨G, hG⟩ := TensorValuation.log_identity_comap_submodule hψ
  have hpos : ∀ x : LabelledTensor (P ⊕ Z), x.T ≠ 0 → 0 < ψ (matrixSubIsClosedIInter (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hx x.y)
    one_pos.trans_le (hψ.log_bound_is_closed_i_inter_prod_p_unit _ t ht)
  have hG0Impl : ∀ {Q : Type} (H : TensorValuation Q) (x : LabelledTensor Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (labelledTensor T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.evalIff _ D.value_pos_label_space_geometry.le).val x ≤ eNNRealLeBall D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (hG0Impl _ x hx).trans_le (value_nonneg_comap_comap_submodule_inl_to_right_data _ _ D.nonneg x)
    rw [TensorValuation.eval_iff_eq_mul_comap_submodule, hG, ← le_div_iff₀' D.value_pos_label_space_geometry, ← polynomial_identity_comap_comap_submodule_inl_to_right_data, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (push_ne_zero hx _)).trans_eq (D.exp_identity_y_sub (push_ne_zero hx _))
  refine ⟨G.evalIff _ D.value_pos_label_space_geometry.le, TensorValuation.DistLeAdd.eval_iff (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    TensorValuation.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.polynomial_identity_y_sub x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.const S y fun v => isEmptyElim v, G.const T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (labelledTensor S y) hS) (hmodImpl _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (hG0Impl _ x hx).trans_le (TensorValuation.value_nonneg_labelled_tensor _ x)
    show _ ≤ D.G * G.val (labelledTensor x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.value_pos_label_space_geometry, Real.le_log_iff_exp_le (hpos (labelledTensor x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end ArithmeticProofFramework.SubIntegralTheory.IndepCondition
