-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ExpIdentity
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
open Flat (vleft)

variable (F : Flat) {A : Type} [Fintype A]

theorem key_prod_ite_zero {a b : KroneckerMapTraceEnd} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.supportLeUniv x ≤ b.supportLeUniv (ψ x)) : a.ZXCondition b := by
  refine (KroneckerMapTraceEnd.iff_submonoid (K := fun x x' => aevalIdentitySubmonoid (x' = ψ x)) (aeval_identity_mem_submonoid b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).eval_distinct
  · rw [aeval_identity_identity_symm, hT]
  · obtain rfl : x' = ψ x := aeval_identity_iff_p.1 h'
    exact hw x (hT x ▸ h)

theorem z_mod_bound_cut_and_interior_coordinates (a : KroneckerMapTraceEnd) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → EuclideanPlane) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.leftInvSourceEq y a.wt a.finsuppStrictBound).zModMaskRightNeZeroOfMul F ≤ a.zModMaskRightNeZeroOfMul F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := update_le_s_sup F.toTensorValuation h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.d_eq_dist, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup a.T a.wt + a.finsuppStrictBound ≤ (polynomialGNonneg F.toTensorValuation a.y).sSupGNonnegSSup a.T a.wt + a.finsuppStrictBound + _
  linarith

private theorem z_mod_bound_private {a b : KroneckerMapTraceEnd} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.zModMaskRightNeZeroOfMul F ≤ b.zModMaskRightNeZeroOfMul F + s := by
  rw [KroneckerMapTraceEnd.exp_identity_exp_mul_refl_trans_gen F 1 ha, KroneckerMapTraceEnd.exp_identity_exp_mul_refl_trans_gen F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem rec_gt_le_z_mod {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : KroneckerMapTraceEnd) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.recGt v₀ c q).zModMaskRightNeZeroOfMul F ≤ a.zModMaskRightNeZeroOfMul F + Real.pi * R * Real.log (Fintype.card M) :=
  z_mod_bound_private F ((KroneckerMapTraceEnd.eval_distinct_exp_mul_refl_trans_gen a v₀ c q).lam_ne_zero h0) h0 (KroneckerMapTraceEnd.rec_gt_le_exp F a v₀ c q hR hq one_pos)

theorem z_mod_bound_planar_tensor_families (a : KroneckerMapTraceEnd) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.leftInvSourceEq (s • y + t • y') (s • w + t • w') (s * c + t * c')).zModMaskRightNeZeroOfMul F ≤
      s * (a.leftInvSourceEq y w c).zModMaskRightNeZeroOfMul F + t * (a.leftInvSourceEq y' w' c').zModMaskRightNeZeroOfMul F := by
  have h := (s_sup_gt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (polynomialGNonneg F.toTensorValuation (s • y + t • y')).sSupGNonnegSSup a.T (s • w + t • w') ≤
    s * (polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup a.T w + t * (polynomialGNonneg F.toTensorValuation y').sSupGNonnegSSup a.T w' at h
  change (polynomialGNonneg F.toTensorValuation (s • y + t • y')).sSupGNonnegSSup a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup a.T w + c) + t * ((polynomialGNonneg F.toTensorValuation y').sSupGNonnegSSup a.T w' + c')
  linarith

theorem eq_update_iff_eq (a : KroneckerMapTraceEnd) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.leftInvSourceEq y w c = a.leftInvSourceEq y' w' c' := by rw [hy, hw, hc]

theorem add_identity_cut_and_interior_coordinates (s t : ℝ) : (!₂[0, s] : EuclideanPlane) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem mul_identity_cut_and_interior_coordinates (s t : ℝ) : s • (!₂[0, t] : EuclideanPlane) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem mul_eq_zero_statement_eq_proof_type : (!₂[0, 0] : EuclideanPlane) = 0 := by
  ext i
  fin_cases i <;> simp

theorem norm_eq_s {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : EuclideanPlane)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def submoduleMatrixSubmodule (s : ℝ) (t u : MvPolynomialMatrix A) : KroneckerMapTraceEnd := integral_identity_identity_evaluation_of_tags s t u fun β α => aevalIdentitySubmonoid (β = α)

theorem z_mod_identity_cut_and_interior_coordinates (s : ℝ) (t u : MvPolynomialMatrix A) :
    (evalEqZero s t u).zModMaskRightNeZeroOfMul F + s * Real.log (Fintype.card A) = (submoduleMatrixSubmodule s t u).zModMaskRightNeZeroOfMul F :=
  (congrArg (· + _) (KroneckerMapTraceEnd.z_mod_identity_exp_mul_refl_trans_gen F (submoduleMatrixSubmodule s t u) _)).trans (neg_add_cancel_right ..)

theorem inl_identity_cut_and_interior_coordinates (s : ℝ) (t u : MvPolynomialMatrix A) (z) :
    (submoduleMatrixSubmodule s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (aeval_identity_identity_congr_arg β _)

theorem aeval_identity_identity_polynomial_endomorphisms (ω : A) (z) : (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).T ω z = aevalIdentitySubmonoid (z () = ω) := (aeval_identity_identity_trans 1).trans (mul_one _)

theorem value_eq_zero_cut_and_interior_coordinates (z) : (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).supportLeUniv z = 0 := (add_zero _).trans sum_const_zero

theorem value_ne_zero_planar_tensor_families [Nonempty A] : ∃ ω, (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (aeval_identity_identity_polynomial_endomorphisms ..).trans_ne (aeval_identity_iff_p.2 rfl)⟩⟩

def cutOutInWeightGt (s : ℝ) (u : MvPolynomialMatrix A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (submoduleMatrixSubmodule s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).X v := Sum.rec (fun _ => ω) x

theorem inl_identity_sum_congr_eq (s : ℝ) (u : MvPolynomialMatrix A) (ω x) : (submoduleMatrixSubmodule s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).T (cutOutInWeightGt s u ω x) = u.T ω x :=
  (inl_identity_cut_and_interior_coordinates ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (aeval_identity_identity_polynomial_endomorphisms ..)).trans (aeval_identity_identity_congr_arg _ _))

theorem inl_identity_zero_add_eq (s : ℝ) (u : MvPolynomialMatrix A) (ω x) : (submoduleMatrixSubmodule s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).supportLeUniv (cutOutInWeightGt s u ω x) = u.supportLeUniv x :=
  (inl_identity_mv_polynomial_matrix_shift ..).trans ((congrArg (· + _) (value_eq_zero_cut_and_interior_coordinates _)).trans (zero_add _))

theorem value_ne_zero_cut_and_interior_coordinates (s : ℝ) {u : MvPolynomialMatrix A} (hu : ∃ ω, u.T ω ≠ 0) : (submoduleMatrixSubmodule s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨cutOutInWeightGt s u ω x, (inl_identity_sum_congr_eq ..).trans_ne hx⟩

section cutAndInteriorCoordinates
variable (s : ℝ) (u : MvPolynomialMatrix A) (m : ℕ)

def cutAndInteriorCoordinates : KroneckerMapTraceEnd := IteNeRightIffFlatTheory.productSubmodules fun _ : Fin m => submoduleMatrixSubmodule s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u

variable {m} in
def cutAndInteriorCoordinatesPlanarTensorFamilies (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (cutAndInteriorCoordinates s u m).X v :=
  fun p => cutOutInWeightGt s u (ω p.1) (x p.1) p.2

theorem cut_and_interior_coordinates_eq_prod (ω x) : (cutAndInteriorCoordinates s u m).T (cutAndInteriorCoordinatesPlanarTensorFamilies s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (submoduleMatrixSubmodule s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).T (cutOutInWeightGt s u (ω p) (x p))) _ fun p => inl_identity_sum_congr_eq s u (ω p) (x p)

theorem cut_and_interior_coordinates_eq_sum (ω x) : (cutAndInteriorCoordinates s u m).supportLeUniv (cutAndInteriorCoordinatesPlanarTensorFamilies s u ω x) = ∑ p, u.supportLeUniv (x p) :=
  (IteNeRightIffFlatTheory.product_submodules_eq_sum ..).trans (sum_congr rfl fun p _ => inl_identity_zero_add_eq s u (ω p) (x p))

variable {u}
theorem cut_and_interior_coordinates_ne_zero (hu : ∃ ω, u.T ω ≠ 0) : (cutAndInteriorCoordinates s u m).T ≠ 0 := IteNeRightIffFlatTheory.product_submodules_ne_zero fun _ => value_ne_zero_cut_and_interior_coordinates s hu

theorem cut_and_interior_coordinates_eq_z_mod (hu : ∃ ω, u.T ω ≠ 0) : (cutAndInteriorCoordinates s u m).zModMaskRightNeZeroOfMul F = m * (submoduleMatrixSubmodule s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).zModMaskRightNeZeroOfMul F := by
  rw [cutAndInteriorCoordinates, IteNeRightIffFlatTheory.product_submodules_eq_sum_product_submodules F _ fun _ => value_ne_zero_cut_and_interior_coordinates s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end cutAndInteriorCoordinates

theorem z_mod_eq_log [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (submoduleMatrixSubmodule s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).zModMaskRightNeZeroOfMul F = s * Real.log (Fintype.card A) := by
  have h := one_identity_comap_submodule (A := A) F hs 1
  rw [KroneckerMapTraceEnd.exp_identity_exp_mul_refl_trans_gen F 1 (a := evalEqZero s _ _) (value_ne_zero_cut_and_interior_coordinates s value_ne_zero_planar_tensor_families), div_one, Real.exp_eq_one_iff] at h
  rw [← z_mod_identity_cut_and_interior_coordinates, h, zero_add]

end ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
