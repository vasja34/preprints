-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem eval_iff_identity (e : MvPolynomialMatrix A) (a b : ℝ) : (e.evalIff a).evalIff b = e.evalIff (b * a) := by
  simp only [MvPolynomialMatrix.evalIff, smul_smul, mul_assoc]

omit [Fintype A] in
theorem one_point_identity_ack_membership_identity (e : MvPolynomialMatrix A) : e.up 0 = e := by
  simp only [MvPolynomialMatrix.up, add_zero]

omit [Fintype A] in
theorem eval_iff_identity_planar_tensor_families (e : MvPolynomialMatrix A) (c t : ℝ) : (e.up c).evalIff t = (e.evalIff t).up (t * c) := by
  simp only [MvPolynomialMatrix.up, MvPolynomialMatrix.evalIff, mul_add]
  rfl

theorem eval_iff_identity_eval_iff (t : ℝ) : (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).evalIff t = MvPolynomialMatrix.sub_polynomial_matrix_congruence A := by
  simp only [MvPolynomialMatrix.sub_polynomial_matrix_congruence, MvPolynomialMatrix.evalIff, smul_zero, mul_zero]

theorem ideal_membership_eq_zero : (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).idealMembership = 0 := by
  simp [MvPolynomialMatrix.sub_polynomial_matrix_congruence, MvPolynomialMatrix.idealMembership]

theorem product_submodules_identity {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, MvPolynomialMatrix (B p)) (c : P → ℝ) :
    (MvPolynomialMatrix.productSubmodules fun p => (e p).up (c p)) = (MvPolynomialMatrix.productSubmodules e).up (∑ p, c p) := by
  simp only [MvPolynomialMatrix.productSubmodules, MvPolynomialMatrix.up, sum_add_distrib]
  rfl

theorem value_ne_zero_planar_tensor_families [Nonempty A] : ∃ ω, (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [MvPolynomialMatrix.sub_polynomial_matrix_congruence] at h1

theorem value_ne_zero_eval_iff_bound (s : ℝ) {u : MvPolynomialMatrix A} (hu : ∃ ω, u.T ω ≠ 0) : (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [evalEqZero, integral_identity_identity_evaluation_of_tags, KroneckerMapTraceEnd.up, MvPolynomialMatrix.sub_polynomial_matrix_congruence, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem eval_iff_identity_eval_iff_bound (s t : ℝ) (τ u : MvPolynomialMatrix A) : evalEqZero (t * s) (τ.evalIff t) (u.evalIff t) = (evalEqZero s τ u).evalIff t := by
  simp only [evalEqZero, integral_identity_identity_evaluation_of_tags, KroneckerMapTraceEnd.up, KroneckerMapTraceEnd.evalIff, KroneckerMapTraceEnd.leftInvSourceEq, MvPolynomialMatrix.evalIff]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem eval_iff_eq_z_mod (hF : F.IsPositivelyHomogeneous) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : MvPolynomialMatrix A) :
    (evalEqZero (t * s) (τ.evalIff t) (u.evalIff t)).zModMaskRightNeZeroOfMul F = t * (evalEqZero s τ u).zModMaskRightNeZeroOfMul F := by
  rw [eval_iff_identity_eval_iff_bound, KroneckerMapTraceEnd.eval_iff_eq_z_mod_exp_mul_refl_trans_gen F hF _ ht]

theorem z_mod_identity_eval_iff_bound (s c : ℝ) (τ u : MvPolynomialMatrix A) : (evalEqZero s (τ.up c) u).zModMaskRightNeZeroOfMul F = (evalEqZero s τ u).zModMaskRightNeZeroOfMul F + c := by
  rw [← KroneckerMapTraceEnd.z_mod_identity_exp_mul_refl_trans_gen]
  congr 1
  simp only [evalEqZero, integral_identity_identity_evaluation_of_tags, KroneckerMapTraceEnd.up, MvPolynomialMatrix.up]
  congr 1
  ring

theorem eval_iff_eq_mv_polynomial (hF : F.IsPositivelyHomogeneous) {t : ℝ} (ht : 0 ≤ t) (τ : MvPolynomialMatrix A) : (τ.evalIff t).mvPolynomialIteFalseRify F = t * τ.mvPolynomialIteFalseRify F := by
  have h := eval_iff_eq_z_mod F hF 0 ht τ (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)
  rwa [mul_zero, eval_iff_identity_eval_iff] at h

theorem mv_polynomial_identity_eval_iff_bound (c : ℝ) (τ : MvPolynomialMatrix A) : (τ.up c).mvPolynomialIteFalseRify F = τ.mvPolynomialIteFalseRify F + c := z_mod_identity_eval_iff_bound F 0 c τ _

theorem exp_identity_eval_iff_bound {a : KroneckerMapTraceEnd} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.zModMaskRightNeZeroOfMul F / G) := by simp [KroneckerMapTraceEnd.ex, h]

theorem z_mod_eq_zero_eval_iff_bound [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).zModMaskRightNeZeroOfMul F = 0 := by
  have h := one_identity_comap_submodule (A := A) F hs 1
  rwa [exp_identity_eval_iff_bound F (value_ne_zero_eval_iff_bound s value_ne_zero_planar_tensor_families), div_one, Real.exp_eq_one_iff] at h

theorem z_mod_bound_eval_iff_bound (s : ℝ) {τ u : MvPolynomialMatrix A} (h : (evalEqZero s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (evalEqZero 0 τ (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).T ≠ 0) :
    (evalEqZero s τ u).zModMaskRightNeZeroOfMul F ≤ (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).zModMaskRightNeZeroOfMul F + τ.mvPolynomialIteFalseRify F := by
  have cut := KroneckerMapTraceEnd.ZXCondition.z_mod_bound F (z_x_condition_shift_tag_kronecker_map s τ u) h
  rwa [KroneckerMapTraceEnd.submatrix_identity_product_submodules F (value_ne_zero_eval_iff_bound s hu) (by exact hτ), KroneckerMapTraceEnd.shift_eq_z_mod F _ hτ] at cut

theorem z_mod_bound_planar_tensor_families (a : KroneckerMapTraceEnd) (h : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.leftInvSourceEq ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).zModMaskRightNeZeroOfMul F ≤
      (1 - θ) * (a.leftInvSourceEq y w c).zModMaskRightNeZeroOfMul F + θ * (a.leftInvSourceEq y' w' c').zModMaskRightNeZeroOfMul F := by
  have key := KroneckerMapTraceEnd.add_le_pow_exp_mul_refl_trans_gen F a y y' w w' c c' hθ one_pos
  rw [exp_identity_eval_iff_bound F (by exact h), exp_identity_eval_iff_bound F (by exact h), exp_identity_eval_iff_bound F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem eval_iff_bound_planar_tensor_families {τ u : MvPolynomialMatrix A} (h : (evalEqZero 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (evalEqZero ((1 - θ) * s + θ * s') τ (u.evalIff ((1 - θ) * a + θ * a'))).zModMaskRightNeZeroOfMul F ≤
      (1 - θ) * (evalEqZero s τ (u.evalIff a)).zModMaskRightNeZeroOfMul F + θ * (evalEqZero s' τ (u.evalIff a')).zModMaskRightNeZeroOfMul F := by
  refine le_of_eq_of_le ?_ (z_mod_bound_planar_tensor_families F (evalEqZero 0 τ u) h (evalEqZero s τ (u.evalIff a)).y (evalEqZero s' τ (u.evalIff a')).y
    (evalEqZero s τ (u.evalIff a)).wt (evalEqZero s' τ (u.evalIff a')).wt (evalEqZero s τ (u.evalIff a)).finsuppStrictBound (evalEqZero s' τ (u.evalIff a')).finsuppStrictBound hθ)
  congr 1
  simp only [evalEqZero, integral_identity_identity_evaluation_of_tags, KroneckerMapTraceEnd.up, KroneckerMapTraceEnd.leftInvSourceEq, MvPolynomialMatrix.evalIff]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
