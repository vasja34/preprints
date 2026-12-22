-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace submoduleExpandCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {q : ℕ}

def basisMonomialsConstr (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def linearMapMulLeftExpandCondition (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem expand_identity_expand_condition (r : ℕ) (f : K[X]) : linearMapMulLeftExpandCondition K q r f = X ^ r * expand K q f := rfl

theorem pow_identity_basis_monomials_constr (r i : ℕ) : basisMonomialsConstr K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X : K[X]) ^ (i / q) else 0) i
  simpa only [basisMonomialsConstr, coe_basisMonomials, monomial_one_right_eq_X_pow] using this

theorem s_eq_t_expand_condition {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem add_iff_local_conditions_at_points {r : ℕ} (hr : r < q) (i j : ℕ) : i = q * j + r ↔ i % q = r ∧ j = i / q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm

theorem coeff_identity_expand_condition {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) : (basisMonomialsConstr K q r f).coeff j = f.coeff (q * j + r) := by
  have : lcoeff K j ∘ₗ basisMonomialsConstr K q r = lcoeff K (q * j + r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, pow_identity_basis_monomials_constr,
      coeff_X_pow, eq_comm (a := q * j + r), add_iff_local_conditions_at_points hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f

theorem get_identity {r : ℕ} (hr : r < q) (e : ℕ) : comapEqValuation K q r e = matrixMaximalIdealMembership (basisMonomialsConstr K q r) e _ := by
  ext j i
  simp [comapEqValuation, matrixMaximalIdealMembership, coeff_identity_expand_condition hr, coeff_X_pow, eq_comm]

theorem add_iff_expand_condition {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem degree_strict_bound_expand_condition {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e) (h : ∀ j, q * j + r < e → j < e') :
    (basisMonomialsConstr K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [coeff_identity_expand_condition hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)

theorem expand_eq_mul_expand_condition (hq : 0 < q) (r : ℕ) (a f : K[X]) : basisMonomialsConstr K q r (expand K q a * f) = a * basisMonomialsConstr K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have : basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K (X ^ (q * n)) = LinearMap.mulLeft K (X ^ n) ∘ₗ basisMonomialsConstr K q r :=
      s_eq_t_expand_condition fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, pow_identity_basis_monomials_constr, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]

theorem sum_eq_linear_map (hq : 0 < q) : ∑ r : Fin q, linearMapMulLeftExpandCondition K q r ∘ₗ basisMonomialsConstr K q r = LinearMap.id :=
  s_eq_t_expand_condition fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [pow_identity_basis_monomials_constr, expand_identity_expand_condition, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, pow_identity_basis_monomials_constr, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]

theorem frame_iff {a : GradedFamily M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, arithmeticAction M.W (comapEqValuation K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r : Fin q => (a _).comap (comapEqValuation K q r e)) r :) h, fun h => ?_⟩
  rw [GradedFamily.pull, ← Finset.inf_univ_eq_iInf]
  exact (SubmoduleSystem.Sub.inf_identity _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)

theorem sum_identity_expand_condition (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    matrixMaximalIdealMembership T e e' = ∑ r : Fin q, matrixMaximalIdealMembership (T ∘ₗ linearMapMulLeftExpandCondition K q r) ((e + q - 1 - r) / q) e' * comapEqValuation K q r e := by
  have : T = ∑ r : Fin q, (T ∘ₗ linearMapMulLeftExpandCondition K q r) ∘ₗ basisMonomialsConstr K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← sum_eq_linear_map hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, matrix_identity_maximal_ideal_membership_local_conditions_at_points]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [get_identity r.2, matrix_identity_maximal_ideal_membership _ _ _ fun i hi => degree_strict_bound_expand_condition r.2 (degree_lt_e_maximal_ideal_membership hi) fun j => (add_iff_expand_condition r.2 e j).2]

theorem pull_bound (hq : 0 < q) {a : GradedFamily M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (matrixMaximalIdealMembership (T ∘ₗ linearMapMulLeftExpandCondition K q r) _ e') ≤ B) :
    (a.pull q e).map (matrixMaximalIdealMembership T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [sum_identity_expand_condition hq, arithmetic_action_identity_maximal_ideal_membership]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [arithmetic_action_identity]
  exact h r r.2 ⟨_, frame_iff.1 hx r, rfl⟩

theorem pull_in_proof_expand_condition {a : GradedFamily M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (matrixMaximalIdealMembership (basisMonomialsConstr K q r) e _) ≤ a ((e + q - 1 - r) / q)) : B ≤ a.pull q e :=
  le_iInf fun r => by rw [get_identity r.2]; exact SubmoduleSystem.Sub.comap_submodule_iff.1 (h r r.2)

theorem pull_bound_expand_condition {a b : GradedFamily M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) : a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => SubmoduleSystem.Sub.monotone_setoid _ (h r r.2)

theorem pull_bound_local_conditions_at_points (hq : 0 < q) {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a.pull q e).map (polyMulMatrix u e e') ≤ a.pull q e' := by
  refine pull_in_proof_expand_condition fun r hr => ?_
  rw [matrix_identity_local_conditions_at_points, matrix_identity_omega _ _ _ fun i hi => degree_strict_bound le_rfl (degree_lt_e_maximal_ideal_membership hi) he]
  refine pull_bound hq _ fun s hs => ?_
  have op : (basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ linearMapMulLeftExpandCondition K q s =
      LinearMap.mulLeft K (basisMonomialsConstr K q r (u * X ^ s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, expand_identity_expand_condition]
    rw [← mul_assoc, mul_comm, expand_eq_mul_expand_condition hq, mul_comm]
  rw [op, ← matrix_identity_local_conditions_at_points]
  rcases eq_or_ne (basisMonomialsConstr K q r (u * X ^ s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show polyMulMatrix (0 : K[X]) _ _ = 0 by ext; simp [polyMulMatrix], arithmetic_action_eq_zero]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, n = (e + q - 1 - s) / q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine range_nat_degree_le h ?_
  have h₁ : q * n + s < e := (add_iff_expand_condition hs e n).1 (by omega)
  have h₂ : q * (basisMonomialsConstr K q r (u * X ^ s)).natDegree + r ≤ u.natDegree + s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, coeff_identity_expand_condition hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (add_iff_expand_condition hr e' (n + (basisMonomialsConstr K q r (u * X ^ s)).natDegree)).2 (by rw [mul_add]; omega)
  omega

def ExpandCondition (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem pull_is_saturated (hq : ExpandCondition K q) {a : GradedFamily M} (h : a.IsSaturated) (hm : a.FamIsSaturatedCondition) : (a.pull q).IsSaturated := by
  intro α β e hNeInProof
  rw [matrix_identity_saturated_families]
  refine le_antisymm (pull_in_proof_expand_condition fun r hr => ?_)
    (SubmoduleSystem.Sub.comap_submodule_iff.1 (pull_bound_local_conditions_at_points hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne' : (α ^ q, β ^ q) ≠ 0 := fun h0 => hNeInProof (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx : (e + q - 1 - r) / q + 1 = (e + q + q - 1 - r) / q := by
    rw [show e + q + q - 1 - r = e + q - 1 - r + q by omega, Nat.add_div_right _ hq.1]
  have lin : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← SubmoduleSystem.Sub.comap_submodule_iff, matrix_identity_saturated_families, matrix_identity_local_conditions_at_points (C (α ^ q) * X + C (β ^ q)), idx,
    matrix_identity_omega _ _ _ fun i hi => degree_strict_bound_expand_condition hr (degree_lt_e_maximal_ideal_membership hi) fun j => (add_iff_expand_condition hr e j).2]
  have op : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ basisMonomialsConstr K q r =
      basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1) * (C α * X + C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, expand_eq_mul_expand_condition hq.1]
  have deg : ((C α * X + C β) ^ (q - 1)).natDegree ≤ q - 1 := by simpa using natDegree_pow_le_of_le (q - 1) lin
  have totalDegreeLeMul := natDegree_mul_le (p := (C α * X + C β) ^ (q - 1)) (q := C α * X + C β)
  rw [op, ← matrix_identity_omega _ _ _ fun i hi => degree_strict_bound le_rfl (degree_lt_e_maximal_ideal_membership hi) (show _ ≤ e + q by omega), ← matrix_identity_local_conditions_at_points,
    ← e_identity_maximal_ideal_membership _ _ (e' := e + 1) _ (by omega), ← get_identity hr, SubmoduleSystem.Sub.comap_submodule_iff]
  refine le_trans ?_ (iInf_le (fun r : Fin q => (a _).comap (comapEqValuation K q r (e + q))) ⟨r, hr⟩)
  exact (SubmoduleSystem.Sub.mono_identity _ (SubmoduleSystem.Sub.comap_submodule_iff.2 le_rfl)).trans (pull_bound_local_conditions_at_points hq.1 hm (by omega))

theorem pull_le_s (hq : 0 < q) {a : GradedFamily M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (monomialRow (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (monomialRow p e) ≤ S := by
  have : monomialRow p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (monomialRow (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * comapEqValuation K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (add_iff_expand_condition hr e (i / q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i / q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (add_iff_expand_condition hr e (i / q + n)).1 (by omega)
      simp only [monomialRow, comapEqValuation, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i : ℕ) / q + n + 1 - 1 - i / q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [comapEqValuation, ite_eq_right fun h' => h (Fin.ext ((add_iff_local_conditions_at_points hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [comapEqValuation, ite_eq_right fun h' => h (Fin.ext ((add_iff_local_conditions_at_points r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, arithmetic_action_identity_maximal_ideal_membership]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [act_identity, arithmetic_action_identity]
  exact Submodule.smul_mem _ _ (h _ ⟨_, frame_iff.1 hx r, rfl⟩)

theorem fam_identity_expand_condition (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hl : rowPolynomial g' 0 ^ q = expand K q (rowPolynomial g 0)) {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) :
    maximalIdealMembership g' (fun j => A (j / q)) e = GradedFamily.pull q (maximalIdealMembership g A) e := by
  refine le_antisymm (pull_in_proof_expand_condition fun r hr => ?_) ?_
  · refine matrix_bound_maximal_ideal_membership g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨basisMonomialsConstr K q r (rowPolynomial g' 0 ^ (i % q) * rowPolynomial g' 1 ^ (e - 1 - i)),
      degree_strict_bound_expand_condition hr (degree_strict_bound (nat_degree_le_n g' 0 _) (degree_lt_sub g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (add_iff_expand_condition hr e (j + i / q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← expand_eq_mul_expand_condition hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', linearIndependentMemSubmodule]
  · rw [← SubmoduleSystem.Sub.matrix_eq_s (GradedFamily.pull q (maximalIdealMembership g A) e), ← matrix_eq_one_maximal_ideal_membership]
    refine pull_bound hq _ fun r hr => ?_
    refine matrix_bound_maximal_ideal_membership g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X ^ r * expand K q (rowPolynomial g 1 ^ ((e + q - 1 - r) / q - 1 - i)), degree_lt_e ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (add_iff_expand_condition hr e (i + n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (nat_degree_le_n g 1 n)
      rw [show (e + q - 1 - r) / q - 1 - i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, expand_identity_expand_condition, linearIndependentMemSubmodule, map_mul, map_pow, ← hl, pow_mul]
      ring

end submoduleExpandCondition
end BinaryForms
end ArithmeticProofFramework
