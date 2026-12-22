-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.GradedFamily

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace submoduleExpandCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem degree_lt_e {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem degree_lt_e_nat_degree {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact WithBot.bot_lt_coe e
  · exact degree_lt_e (h hf)

theorem degree_strict_bound {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e) (h : e + m ≤ e') :
    (u * f).degree < e' := degree_lt_e_nat_degree fun hNeInProof => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul hNeInProof)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem degree_lt_e_maximal_ideal_membership {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e := degree_lt_e (by simpa using h)

theorem nat_degree_le_one_maximal_ideal_membership (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (rowPolynomial g i).natDegree ≤ 1 := natDegree_linear_le

theorem nat_degree_le_n (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) : (rowPolynomial g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (nat_degree_le_one_maximal_ideal_membership g i)

def linearIndependentMemSubmodule (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := rowPolynomial g 0 ^ j * rowPolynomial g 1 ^ (e - 1 - j)

theorem degree_lt_sub (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (rowPolynomial g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  degree_lt_e (by have := nat_degree_le_n g 1 (e - 1 - j); omega)

theorem degree_lt_e_local_conditions_at_points (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (linearIndependentMemSubmodule g e j).degree < e :=
  degree_strict_bound (nat_degree_le_n g 0 j) (degree_lt_sub g h) (by omega)

theorem sum_identity_maximal_ideal_membership {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]} (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • linearIndependentMemSubmodule g e j := by
  have hu : IsUnit (symPowMatrix g e).det := (matrix_ne_zero_with_bot_homogenize hg e).isUnit
  refine ⟨(symPowMatrix g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have : (symPowMatrix g e).mulVec ((symPowMatrix g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [symPowMatrix, linearIndependentMemSubmodule, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [AddMonoidAlgebra.coeff_smul_apply, (degree_lt_iff_coeff_zero _ e).1 (degree_lt_e_local_conditions_at_points g j.2) n hn, smul_zero]).symm

def inlIdentity (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def matrixMaximalIdealMembership (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K := fun r i => (T (X ^ (i : ℕ))).coeff r

theorem inl_identity_iff (e : ℕ) (c : K) (f : K[X]) (w : M.W) : inlIdentity e (c • f) w = c • inlIdentity e f w := by
  funext r; simp [inlIdentity, mul_smul]
theorem inl_identity_identity_maximal_ideal_membership {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    inlIdentity e (∑ j ∈ s, f j) w = ∑ j ∈ s, inlIdentity e (f j) w := by
  funext r; simp [inlIdentity, finsetSum_coeff, Finset.sum_smul]

theorem matrix_identity_local_conditions_at_points (u : K[X]) (e e' : ℕ) : polyMulMatrix u e e' = matrixMaximalIdealMembership (LinearMap.mulLeft K u) e e' := rfl

theorem coeff_identity_maximal_ideal_membership (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  have : f = ∑ i : Fin e, f.coeff i • X ^ (i : ℕ) := by
    rw [sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [finsetSum_coeff, mul_comm]

theorem arithmetic_action_eq_inl_identity (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e) (w : M.W) :
    arithmeticAction M.W (matrixMaximalIdealMembership T e e') (inlIdentity e f w) = inlIdentity e' (T f) w := by
  funext r
  simp only [arithmetic_action_eq_sum, matrixMaximalIdealMembership, inlIdentity, ← mul_smul, ← Finset.sum_smul, coeff_identity_maximal_ideal_membership T hf]

theorem matrix_identity_maximal_ideal_membership (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e') :
    matrixMaximalIdealMembership S e' e'' * matrixMaximalIdealMembership T e e' = matrixMaximalIdealMembership (S ∘ₗ T) e e'' := by
  ext r i
  exact coeff_identity_maximal_ideal_membership S (h i i.2) r

theorem matrix_identity_omega (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) : (A.map (matrixMaximalIdealMembership T e e')).map (matrixMaximalIdealMembership S e' e'') = A.map (matrixMaximalIdealMembership (S ∘ₗ T) e e'') := by
  rw [SubmoduleSystem.Sub.h_identity, matrix_identity_maximal_ideal_membership S T e'' h]

theorem e_identity_maximal_ideal_membership (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') (A : M.Sub (Fin e)) :
    (A.map (polyMulMatrix u e e')).map (polyMulMatrix v e' e'') = A.map (polyMulMatrix (v * u) e e'') := by
  rw [matrix_identity_local_conditions_at_points, matrix_identity_local_conditions_at_points, matrix_identity_local_conditions_at_points, matrix_identity_omega _ _ _ fun i hi => degree_strict_bound le_rfl (degree_lt_e_maximal_ideal_membership hi) h,
    LinearMap.mulLeft_mul]

theorem matrix_eq_one_maximal_ideal_membership (e : ℕ) : matrixMaximalIdealMembership (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [matrixMaximalIdealMembership, coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem matrix_identity_maximal_ideal_membership_local_conditions_at_points {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    matrixMaximalIdealMembership (∑ j ∈ s, T j) e e' = ∑ j ∈ s, matrixMaximalIdealMembership (T j) e e' := by
  ext r i
  simp [matrixMaximalIdealMembership, finsetSum_coeff, Matrix.sum_apply]

theorem arithmetic_action_identity_maximal_ideal_membership {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, arithmeticAction M.W (t j) x := by
  funext r
  simp only [arithmetic_action_eq_sum, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem arithmetic_action_eq_inl_identity_maximal_ideal_membership (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    arithmeticAction M.W (symPowMatrix g e) x = ∑ i : Fin e, inlIdentity e (linearIndependentMemSubmodule g e i) (x i) := by
  funext r
  simp only [arithmetic_action_eq_sum, Finset.sum_apply]
  rfl

def maximalIdealMembership (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (piSubspace fun j : Fin e => A j).map (symPowMatrix g e)

theorem submodule_system_sub_gt_maximal_ideal_membership (A : ℕ → M.Sub Unit) (e : ℕ) : maximalIdealMembership 1 A e = piSubspace fun j : Fin e => A j := by
  rw [maximalIdealMembership, matrix_eq_one_with_bot_homogenize, SubmoduleSystem.Sub.matrix_eq_s]

theorem inl_identity_membership_maximal_ideal_membership (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e) {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : inlIdentity e (linearIndependentMemSubmodule g e j) w ∈ (maximalIdealMembership g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (iff_equiv_identity _ _).2 fun i => ?_, ?_⟩
  · by_cases h : i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [arithmetic_action_eq_inl_identity_maximal_ideal_membership, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [inlIdentity, h]

theorem inl_identity_membership {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    inlIdentity e (rowPolynomial g 0 ^ i * f) w ∈ (maximalIdealMembership g A e).1 := by
  obtain ⟨c, rfl⟩ := sum_identity_maximal_ideal_membership hg hf
  rw [Finset.mul_sum, inl_identity_identity_maximal_ideal_membership]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have : rowPolynomial g 0 ^ i * linearIndependentMemSubmodule g (e - i) j = linearIndependentMemSubmodule g e (i + j) := by
    rw [linearIndependentMemSubmodule, linearIndependentMemSubmodule, pow_add, mul_assoc, show e - i - 1 - j = e - 1 - (i + j) by omega]
  rw [mul_smul_comm, inl_identity_iff, this]
  exact Submodule.smul_mem _ _ (inl_identity_membership_maximal_ideal_membership g A (by omega) (hw _ (by omega)))

theorem matrix_le_b_maximal_ideal_membership (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')} (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → inlIdentity e' (T (linearIndependentMemSubmodule g e i)) w ∈ B.1) :
    (maximalIdealMembership g A e).map (matrixMaximalIdealMembership T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [arithmetic_action_eq_inl_identity_maximal_ideal_membership, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [arithmetic_action_eq_inl_identity T e' (degree_lt_e_local_conditions_at_points g i.2)]
  exact h i i.2 _ ((iff_equiv_identity _ _).1 hx i)

theorem matrix_bound_maximal_ideal_membership (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ) (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (linearIndependentMemSubmodule g e i) = rowPolynomial g' 0 ^ σ i * f) :
    (maximalIdealMembership g A e).map (matrixMaximalIdealMembership T e e') ≤ maximalIdealMembership g' A' e' := by
  refine matrix_le_b_maximal_ideal_membership g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact inl_identity_membership hg' A' (fun r hr => hA i r hr hw) hf

theorem le_induction_base_le_maximal_ideal_membership {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {e e' : ℕ} (he : e ≤ e') : (a e).map (polyMulMatrix 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [matrix_identity_local_conditions_at_points, LinearMap.mulLeft_one, matrix_eq_one_maximal_ideal_membership, SubmoduleSystem.Sub.matrix_eq_s]
  | succ n hn ih =>
    have := (SubmoduleSystem.Sub.mono_identity _ ih).trans (h 0 1 n)
    rw [matrix_identity_saturated_families, e_identity_maximal_ideal_membership _ _ _ (by simpa using hn)] at this
    simpa using this

theorem pow_bound_in_proof_maximal_ideal_membership {a : GradedFamily M} (h : a.FamIsSaturatedCondition) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (polyMulMatrix (X ^ i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using le_induction_base_le_maximal_ideal_membership h he
  | succ i ih =>
    have := (SubmoduleSystem.Sub.mono_identity _ (h 1 0 e)).trans (ih (e := e + 1) (by omega))
    rw [matrix_identity_saturated_families, e_identity_maximal_ideal_membership _ _ _ (by simp)] at this
    simpa [pow_succ] using this

theorem range_nat_degree_le {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (polyMulMatrix u e e') ≤ a e' := by
  have : polyMulMatrix u e e' = ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • polyMulMatrix (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [polyMulMatrix, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, polyMulMatrix, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, arithmetic_action_identity_maximal_ideal_membership]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [act_identity]
  exact Submodule.smul_mem _ _ (pow_bound_in_proof_maximal_ideal_membership h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

end submoduleExpandCondition
end BinaryForms
end ArithmeticProofFramework
