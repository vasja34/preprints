-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.ExpandCondition
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace submoduleExpandCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k q : ℕ}

theorem step_identity_pow_identity (D : Data M k) (e : ℕ) :
    D.sections e = ⨅ v, maximalIdealMembership (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem expand_condition_pow_identity (Λ : Frobenius K) : ExpandCondition K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.apply_eq_pow, ← Λ.apply_eq_pow, ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]

theorem expand_condition (P i : ℕ) [Fact P.Prime] [CharP K P] : ExpandCondition K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]

theorem step_identity_is_integer_step_within (hq : 0 < q) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j : ℝ) = q * (j / q : ℕ) + (j % q : ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr : ((j % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr' : (0 : ℝ) ≤ (j % q : ℕ) := Nat.cast_nonneg _
  rw [L2Filtration.step_bound_in_proof (by exact_mod_cast hq.ne'), hz.1]
  have : ⌈(((q * R : ℕ) : ℝ) - j) / ((q : ℝ≥0) : ℝ)⌉ = (R : ℤ) - (j / q : ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem fam_identity_pow_identity (hq : ExpandCondition K q) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.sections e = GradedFamily.pull q D.sections e := by
  have node : ∀ v, maximalIdealMembership (D'.g v) (fun j => (D'.z v).step (D'.R v - j)) e =
      GradedFamily.pull q (maximalIdealMembership (D.g v) fun j => (D.z v).step (D.R v - j)) e := fun v => by
    rw [← fam_identity_expand_condition hq.1 (D.det v) (D'.det v) (by rw [rowPolynomial, rowPolynomial, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, step_identity_is_integer_step_within hq.1 (D.int v)]
  have comap : ∀ (n : ℕ) (t : Matrix (Fin n) (Fin e) K) (B : Fin k → M.Sub (Fin n)),
      (⨅ v, B v).comap t = ⨅ v, (B v).comap t := fun n t B =>
    GaloisConnection.u_iInf (l := SubmoduleSystem.Sub.map t) (u := SubmoduleSystem.Sub.comap t) fun _ _ => SubmoduleSystem.Sub.comap_submodule_iff
  simp only [step_identity_pow_identity, node, GradedFamily.pull, comap]
  exact iInf_comm

theorem index_distinct_pow_identity (hq : 0 < q) (D D' : Data M k) (hR : D'.sumR = q * D.sumR) (a : ℝ) : D'.sectionCoeffCountAt a ≤ q * D.sectionCoeffCountAt (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ : (q : ℤ) * (⌈a / q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a / q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂ : (q : ℤ) * ((D.sumR : ℤ) - ⌈a / q⌉ + 1) ≤ q * D.sectionCoeffCountAt (a / q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [Data.sectionCoeffCountAt, Int.toNat_le, hR]
  push_cast
  linarith

variable [Infinite K]
theorem pow_identity_expand_condition (hq : ExpandCondition K q) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.saturatedFiltration.fiber p = (q : ℝ≥0) • D.saturatedFiltration.fiber (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine L2Filtration.x_eq_y_sq_eq_sq_value_nonneg_le (fun a => ?_) ?_
  · rw [L2Filtration.step_bound_in_proof (by exact_mod_cast hq.1.ne'), Data.step_identity_value_eq_zero, Data.step_identity_value_eq_zero, NNReal.coe_natCast]
    have idx := index_distinct_pow_identity hq.1 D D' (by simp only [Data.sumR, hR, Finset.mul_sum]) a
    let 𝔟 : SaturatedFamily M := ⟨GradedFamily.pull q (D.saturatedHullFamily (D.sectionCoeffCountAt (a / q))), pull_is_saturated hq (D.is_saturated_saturated_families _) (D.is_saturated_saturated_families _).mul⟩
    have le : D'.saturatedHull (D'.sectionCoeffCountAt a) ≤ 𝔟 := by
      refine D'.is_saturated_bound ((fam_identity_pow_identity hq D D' hg hz hR _).trans_le (pull_bound_expand_condition fun r hr => D.le_rfl_monotone_le ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (add_iff_expand_condition hr _ _).1 h; omega)
    exact (SaturatedFamily.i_sup_mono_submodule_system_le le p).trans (iSup_le fun e => pull_le_s hq.1 p e fun n =>
      le_iSup (fun n => ((D.saturatedHull (D.sectionCoeffCountAt (a / q))).b n).map (monomialRow (p.1 ^ q, p.2 ^ q) n)) n)
  · simp only [L2Filtration.mul_identity_matrix_identity, D.sum_identity_value_eq_zero hp', D'.sum_identity_value_eq_zero hp, hz, Finset.mul_sum, le_refl]

theorem pow_identity_local_conditions_at_points (hq : ExpandCondition K q) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.saturatedFiltration.fiber p = (q : ℝ≥0) • D.saturatedFiltration.fiber (p.1 ^ q, p.2 ^ q) := by
  let E : Data M k := ⟨D'.g, D'.det, D'.pairwise_point_ne, D'.z, fun v => q * D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := nat_abs_identity_sum_identity E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← pow_identity_expand_condition hq D E hg hz (fun _ => rfl) hp]
  simpa using this

end submoduleExpandCondition
end BinaryForms
end ArithmeticProofFramework
