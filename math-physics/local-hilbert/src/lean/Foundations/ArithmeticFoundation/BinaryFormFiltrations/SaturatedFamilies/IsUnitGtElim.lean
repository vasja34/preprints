-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.CountEqProd
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SubEqTop

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace DetFinTwoValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem add_identity_is_unit_gt_elim (p q : K[X]) (e e' : ℕ) : polyMulMatrix (p + q) e e' = polyMulMatrix p e e' + polyMulMatrix q e e' := by
  ext i j
  simp [polyMulMatrix, add_mul]

theorem mul_identity_is_unit_gt_elim (c : K) (p : K[X]) (e e' : ℕ) : polyMulMatrix (C c * p) e e' = c • polyMulMatrix p e e' := by
  ext i j
  simp [polyMulMatrix, mul_assoc]

theorem pow_identity_is_unit_gt_elim (p : K × K) {d j : ℕ} (h : j ≤ d) : ValInjValAddNatTheory.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [ValInjValAddNatTheory.range_identity_with_bot_homogenize, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem mul_eq_eval_is_unit_gt_elim (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    monomialRow p e' * polyMulMatrix q e e' = ValInjValAddNatTheory.val p m q • monomialRow p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := ValInjValAddNatTheory.algebra_map_in_proof_with_bot_homogenize p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [ValInjValAddNatTheory.range_identity_with_bot_homogenize, pow_identity_is_unit_gt_elim p hj] at h
  exact h

theorem pow_ne_zero_is_unit_gt_elim {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, ValInjValAddNatTheory.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [pow_identity_is_unit_gt_elim p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [pow_identity_is_unit_gt_elim p le_rfl, h]⟩

theorem is_homogeneous_eq_add {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = rowPolynomial g 0 * u + C c * rowPolynomial g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := ValInjValAddNatTheory.x_eq_matrix hg (ValInjValAddNatTheory.prodGt (n + 2) p)
  rw [ValInjValAddNatTheory.matrix_eq_prod_gt_with_bot_homogenize] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (ValInjValAddNatTheory.matrix_matrix_lt_e_count_eq_prod g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [ValInjValAddNatTheory.f_identity_with_bot_homogenize deg (ValInjValAddNatTheory.matrix_matrix_lt_e_count_eq_prod g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem comap_submodule_eq_sub_is_unit_gt_elim {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    comap (matrixFrobenius g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMulMatrix (rowPolynomial g 0 ^ q) m (m + q)) := by
  refine comap_submodule_eq_top_sub_eq_top ?_ fun x hx => ?_
  · ext i j
    exact congrFun (ValInjValAddNatTheory.matrix_eq_zero_saturated_families hg q (ValInjValAddNatTheory.degree_lt_e_with_bot_homogenize j)) i
  · obtain ⟨f, hf, rfl⟩ := ValInjValAddNatTheory.degree_eq_prod_gt x
    obtain ⟨u, hu, rfl⟩ := ValInjValAddNatTheory.analytic_at_ne_analytic_order_nat_at hg hf hx
    exact ⟨_, ValInjValAddNatTheory.matrix_eq_prod_gt _ hu _⟩

section CMFieldPropertiesImpl
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem submodule_system_sub (h : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (A j)) : SubmoduleSystem.GeneratedBy 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ SubmoduleSystem.GeneratedBy.inf_gt_pow _ fun j _ => h j

theorem submodule_system_sub_is_unit_gt_elim (h : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (A j)) : SubmoduleSystem.GeneratedBy 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ SubmoduleSystem.GeneratedBy.subring_mem_sup _ fun j _ => h j
end CMFieldPropertiesImpl

variable {e e' e'' : ℕ}

def isUnitGtElim (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (polyMulMatrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem atom_bound (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (polyMulMatrix (X ^ i) e e') ≤ B) : isUnitGtElim A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem sum_range_le {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (polyMulMatrix p e e') ≤ isUnitGtElim A e' := by
  have sum : polyMulMatrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • polyMulMatrix (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [polyMulMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, polyMulMatrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine sum_le_b_app_sub _ _ fun i hi => (matrix_le_s _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem a_identity_is_unit_gt_elim (A : M.Sub (Fin e)) : isUnitGtElim A e = A := by
  refine le_antisymm (atom_bound le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, one_identity_trunc_comap_eq, SubmoduleSystem.Sub.matrix_eq_s]
  · simpa [one_identity_trunc_comap_eq] using sum_range_le (A := A) (p := 1) (e' := e) (by simp)

theorem sub_eq_bot_is_unit_gt_elim (e e' : ℕ) : isUnitGtElim (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [isUnitGtElim]

theorem i_sup_mono_le {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : isUnitGtElim A e' ≤ isUnitGtElim B e' :=
  iSup_mono fun _ => mono_identity _ h

theorem atom_bound_nat_degree_x_pow_le {a : GradedFamily M} (ha : a.FamIsSaturatedCondition) (he : e ≤ e') : isUnitGtElim (a e) e' ≤ a e' :=
  atom_bound he fun i hi => eq_zero_or_pos_subsingleton_le ha fun j hj => by rw [natDegree_X_pow]; omega

theorem e_bound_is_unit_gt_elim (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (isUnitGtElim A e').map (polyMulMatrix q e' e'') ≤ isUnitGtElim A e'' := by
  refine comap_submodule_iff.2 (atom_bound he fun i hi => comap_submodule_iff.1 ?_)
  rw [h_identity, e_identity_trunc_comap_eq q (by simpa using hi)]
  exact sum_range_le (by have := nat_degree_bound_trunc_comap_eq q i; omega)

theorem e_bound_saturated_families (he : e ≤ e') (heImpl : e' ≤ e'') : isUnitGtElim A e'' ≤ isUnitGtElim (isUnitGtElim A e') e'' := by
  refine atom_bound (he.trans heImpl) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← e_identity_trunc_comap_eq _ (e' := e') (by simpa using ha), ← h_identity]
  exact (mono_identity _ (sum_range_le (by simpa using ha))).trans (sum_range_le (by simpa using hb))

theorem exists_eq_add_of_le_le_antisymm_eq {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (isUnitGtElim A e').map (monomialRow p e') = A.map (monomialRow p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine comap_submodule_iff.2 (atom_bound he fun i hi => comap_submodule_iff.1 ?_)
    rw [h_identity, mul_eq_eval_is_unit_gt_elim p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact matrix_le_s _ _ _
  · obtain ⟨j, hj, val⟩ := pow_ne_zero_is_unit_gt_elim hp m
    rw [← smul_mem_map_smul_eq val.isUnit, ← mul_eq_eval_is_unit_gt_elim p (by simpa using hj) rfl, ← h_identity]
    exact mono_identity _ (sum_range_le (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem add_le_pow_is_unit_gt_elim (j : ℕ) : isUnitGtElim A (e + j + 1) ≤
    (isUnitGtElim A (e + j)).map (linearMulMatrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine atom_bound (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := is_homogeneous_eq_add hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, add_identity_is_unit_gt_elim, mul_identity_is_unit_gt_elim]
  refine (add_bound_app_sub _ _ _).trans (sup_le_sup ?_ (matrix_le_s _ _ _))
  rw [← e_identity_trunc_comap_eq _ (e' := e + j) (by omega), ← h_identity, matrix_identity_saturated_families]
  exact mono_identity _ (sum_range_le (by omega))

theorem comap_submodule_le_sub (n : ℕ) :
    comap (polyMulMatrix (rowPolynomial g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) e) := by
  have hp : onePointMatrix g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) d) = comap (monomialRow (onePointMatrix g) (d + 1)) ⊥ := fun d => by
    rw [submodule_system_sub_support_monomial_eq hp, onePointMatrix, neg_neg]
  have val : ValInjValAddNatTheory.val (onePointMatrix g) n (rowPolynomial g 1 ^ n) ≠ 0 := by
    rw [ValInjValAddNatTheory.matrix_matrix_eq_pow]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [onePointMatrix] at h
    linear_combination h
  rw [ker, ker, comap_eq_v, mul_eq_eval_is_unit_gt_elim _ (ValInjValAddNatTheory.nat_degree_le_n g 1 n) (by omega),
    comap_smul_of_is_unit val.isUnit]

theorem add_bound_is_unit_gt_elim {a : GradedFamily M} (ha : a.FamIsSaturatedCondition) (sat : FamDegNatDegreeTruncData a (rowPolynomial g 1) 1) (e j : ℕ) :
    isUnitGtElim (a e) (e + j + 1) ⊓ (a (e + j)).map (linearMulMatrix (g 0 0) (g 0 1) (e + j)) ≤
      (isUnitGtElim (a e) (e + j)).map (linearMulMatrix (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := mono_identity (linearMulMatrix (g 0 0) (g 0 1) (e + j)) (atom_bound_nat_degree_x_pow_le ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (add_le_pow_is_unit_gt_elim hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [s_identity_lattice_systems_and_degrees (a 0) ⊥, SubmoduleSystem.Sub.sub_eq_bot_submodule_system, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := ValInjValAddNatTheory.nat_degree_le_n g 1
  have eRealIsUnitGtElim := ValInjValAddNatTheory.nat_degree_le_one_maximal_ideal_membership g 0
  have logIsUnitGtElim := ValInjValAddNatTheory.nat_degree_le_one_maximal_ideal_membership g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) d)).1 := by
    have := comap_submodule_le_sub (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (submodule_system_iff_arithmetic_action.2 ⟨f₁, x_mem_sub _, e₁⟩)
  have comm : polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * linearMulMatrix (g 0 0) (g 0 1) d =
      linearMulMatrix (g 0 0) (g 0 1) (d + 1 + j) * polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [matrix_identity_saturated_families, matrix_identity_saturated_families, e_identity_trunc_comap_eq _ (by have := nat_degree_le_one (g 0 0) (g 0 1); omega),
      e_identity_trunc_comap_eq _ (by have := deg (j + 1); omega), mul_comm]
  rw [arithmetic_action_identity_comm, comm, ← arithmetic_action_identity_comm] at e₁ ⊢
  have e₂ : f₁ = arithmeticAction M.W (polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (sub_iff_s_identity.1 ((ValCastSuccValSuccTheory.comap_submodule_eq_bot_tendsto_cofinite hl _).le (submodule_system_iff_arithmetic_action.2 (sub_iff_s_identity.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (submodule_system_iff_arithmetic_action.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← e_identity_trunc_comap_eq _ (e' := d + 1) (by omega), ← arithmetic_action_identity_comm]
  exact sum_range_le (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end DetFinTwoValSuccTheory
end BinaryForms
end ArithmeticProofFramework
