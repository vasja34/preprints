-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ScalarColumnImage

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open ProdUnivSuccAboveSumUnivSuccAboveTheory


variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : MvPolynomialMatrix A) (n : ℕ) {δ h R : ℝ}

theorem ideal_membership_bound_eval_iff_le_z_mod (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (recInlUltrafilterRec c n δ h).idealMembership ≤ δ + h + c.idealMembership := by
  have h0 := c.value_nonneg_planar_tensor_families
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (norm_eq_s hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.norm_bound_in_proof_comap_submodule p.2, norm_eq_s hδ]

theorem rec_inl_ne_zero (hc : ∃ ω, c.T ω ≠ 0) {u : MvPolynomialMatrix A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (evalEqZero s (recInlUltrafilterRec c n δ h) u).T ≠ 0 := sym_ne_zero n 0 0 hc hu

private theorem log_bound_eval_iff_le_z_mod (hR : c.idealMembership ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.value_nonneg_planar_tensor_families.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem mv_polynomial_le_log (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (recInlUltrafilterRec c n δ h).mvPolynomialIteFalseRify F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((evalEqZero (δ + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) c).zModMaskRightNeZeroOfMul F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((MvPolynomialMatrix.sub_polynomial_matrix_congruence A).shift !₂[0, δ]).T ω ≠ 0 := value_ne_zero_planar_tensor_families
  have hd : dist (!₂[0, δ + h] : EuclideanPlane) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← add_identity_cut_and_interior_coordinates, add_sub_cancel_left, norm_eq_s hh]
  have hShiftIdentityComapIdentityIdentity : submoduleMatrixSubmodule (δ + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) ((MvPolynomialMatrix.sub_polynomial_matrix_congruence A).shift !₂[0, δ]) =
      (submoduleMatrixSubmodule h (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).shift !₂[0, δ] := by
    refine eq_update_iff_eq (submoduleMatrixSubmodule h (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : EuclideanPlane) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, add_identity_cut_and_interior_coordinates, add_comm h]
    · rfl
  have h₀ := z_mod_identity_cut_and_interior_coordinates F 0 (recInlUltrafilterRec c n δ h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)
  have h₁ := sym_bound F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := sym_le_z_mod F n (δ + h) hc hu
  have hNeInProof : (submoduleMatrixSubmodule 0 (recInlUltrafilterRec c n δ h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).T ≠ 0 := sym_ne_zero n 0 0 hc value_ne_zero_planar_tensor_families
  rw [← rec_inl_eq_sym, KroneckerMapTraceEnd.shift_eq_z_mod F _ hNeInProof, hd] at h₁
  rw [hShiftIdentityComapIdentityIdentity, KroneckerMapTraceEnd.shift_eq_z_mod F _ (value_ne_zero_cut_and_interior_coordinates h value_ne_zero_planar_tensor_families), z_mod_eq_log F hh] at h₂
  rw [z_mod_identity_cut_and_interior_coordinates, MvPolynomialMatrix.mvPolynomialIteFalseRify]
  linarith

open Classical in
theorem adjoin_identity_le_z_mod (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.idealMembership ≤ R) :
    (adjoinIdentity (δ + h) (fun _ : Unit => MvPolynomialMatrix.productSubmodules fun _ : Fin (n + 1) => MvPolynomialMatrix.sub_polynomial_matrix_congruence A)
        (fun i : Fin (n + 1) => MvPolynomialMatrix.productSubmodules fun p => if p = i then MvPolynomialMatrix.sub_polynomial_matrix_congruence A else c) fun _ _ => 1).zModMaskRightNeZeroOfMul F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (evalEqZero δ (recInlUltrafilterRec c n δ h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).zModMaskRightNeZeroOfMul F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := row_le_sym F n (δ + h) hc hR
  have h₂ := sym_bound F n (δ + h) !₂[0, δ] hc value_ne_zero_planar_tensor_families 0
  rw [dist_zero_right, norm_eq_s hδ] at h₂
  rw [z_mod_identity_cut_and_interior_coordinates, rec_inl_eq_sym_sym]
  refine h₁.trans ?_
  linarith [log_bound_eval_iff_le_z_mod c n hR]

theorem eval_iff_le_z_mod (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.idealMembership ≤ R) :
    (evalEqZero δ (recInlUltrafilterRec c n δ h) (c.evalIff (h / (δ + h)))).zModMaskRightNeZeroOfMul F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((evalEqZero (δ + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) c).zModMaskRightNeZeroOfMul F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((evalEqZero (δ + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) c).zModMaskRightNeZeroOfMul F + (δ + h) * Real.log (Fintype.card A)) +
        ((evalEqZero (δ + h) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (c.evalIff 0)).zModMaskRightNeZeroOfMul F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := sym_bound_sym F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (sym_le_z_mod_sym F n (δ + h) hc hR).trans (add_le_add_right (log_bound_eval_iff_le_z_mod c n hR) _)
  have hB := (sym_le_z_mod F n (δ + h) (u := c.evalIff 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [z_mod_identity_cut_and_interior_coordinates, z_mod_identity_cut_and_interior_coordinates, z_mod_identity_cut_and_interior_coordinates, rec_inl_eq_sym_sym]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end ArithmeticProofFramework.FlatRealization
