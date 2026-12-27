-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize

@[expose] public section

open Polynomial Matrix Module
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms.ValInjValAddNatTheory
variable {K : Type} [Field K]

theorem surjective_mul_vec_count_eq_prod {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc : Fintype.card ι + Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have h₁ := t.mulVecLin.finrank_range_add_finrank_ker
  have h₂ : finrank K (LinearMap.ker t.mulVecLin) ≤ finrank K (LinearMap.range s.mulVecLin) :=
    Submodule.finrank_mono fun x hx => h x hx
  have h₃ := s.mulVecLin.finrank_range_le
  have h₄ := (LinearMap.range t.mulVecLin).finrank_le
  rw [finrank_fintype_fun_eq_card] at h₁ h₃ h₄
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range t.mulVecLin) ?_)
  rw [finrank_fintype_fun_eq_card]
  omega

theorem x_identity_count_eq_prod {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h₀ : t * s = 0) (hs : ∀ y, s *ᵥ y = 0 → y = 0) (ht : Function.Surjective t.mulVec)
    (hc : Fintype.card κ ≤ Fintype.card ι + Fintype.card μ) (x : κ → K) (hx : t *ᵥ x = 0) : ∃ y, s *ᵥ y = x := by
  have h₁ := t.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := s.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 ht, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h₁
  rw [LinearMap.ker_eq_bot'.2 hs, finrank_bot, finrank_fintype_fun_eq_card] at h₂
  have hle : LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    change t *ᵥ (s *ᵥ y) = 0
    rw [mulVec_mulVec, h₀, zero_mulVec]
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge hx

section One
variable {g : Matrix (Fin 2) (Fin 2) K}

theorem matrix_eq_trunc_count_eq_prod (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    matrixFrobenius g q e *ᵥ (symPowMatrix g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [matrixFrobenius, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (matrix_ne_zero_with_bot_homogenize hg e).isUnit, Matrix.mul_one]

theorem value_eq_zero_count_eq_prod {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
  simp only [funext_iff, mulVec, dotProduct, trunc, ite_mul, one_mul, zero_mul, Pi.zero_apply]
  constructor
  · intro h j hj
    simpa [Fin.val_inj] using h ⟨j, hj⟩
  · exact fun h i => Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun hij => h j (hij ▸ i.2)

theorem x_eq_matrix (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = symPowMatrix g e *ᵥ y :=
  ⟨(symPowMatrix g e)⁻¹ *ᵥ x, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (matrix_ne_zero_with_bot_homogenize hg e).isUnit, one_mulVec]⟩

theorem matrix_matrix_lt_e_count_eq_prod (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j))).degree < e := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun j _ => ?_)
  exact degree_lt_add (m := 0) (natDegree_C (y j)).le (matrix_matrix_lt_e g j)

theorem analytic_at_ne_analytic_order_nat_at (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : matrixFrobenius g q (m + q) *ᵥ prodGt (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = rowPolynomial g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := x_eq_matrix hg (prodGt (m + q) f)
  rw [hy, matrix_eq_trunc_count_eq_prod hg, value_eq_zero_count_eq_prod] at h
  rw [matrix_eq_prod_gt_with_bot_homogenize] at hy
  refine ⟨_, matrix_matrix_lt_e_count_eq_prod g fun j : Fin m => y (Fin.addNat j q), ?_⟩
  rw [f_identity_with_bot_homogenize hf (matrix_matrix_lt_e_count_eq_prod g y) hy, Finset.mul_sum, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.map (Fin.addNatEmb q))), Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.addNatEmb_apply, Fin.val_addNat, show m + q - 1 - (j + q) = m - 1 - j by omega]
    ring
  · intro j _ hj
    rw [h j, map_zero, zero_mul]
    by_contra hq
    exact hj (Finset.mem_map.2 ⟨⟨j - q, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)

theorem matrix_eq_zero_saturated_families (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    matrixFrobenius g q (m + q) *ᵥ prodGt (m + q) (rowPolynomial g 0 ^ q * u) = 0 := by
  obtain ⟨y, hy⟩ := x_eq_matrix hg (prodGt m u)
  rw [matrix_eq_prod_gt_with_bot_homogenize] at hy
  rw [f_identity_with_bot_homogenize hu (matrix_matrix_lt_e_count_eq_prod g y) hy, Finset.mul_sum]
  have : prodGt (m + q) (∑ j : Fin m, rowPolynomial g 0 ^ q * (C (y j) * (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (m - 1 - j)))) =
      ∑ j : Fin m, symPowMatrix g (m + q) *ᵥ Pi.single (Fin.addNat j q) (y j) := by
    funext i
    rw [prodGt, finsetSum_coeff, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, coeff_C_mul, ← mul_assoc, ← pow_add, add_comm q, mulVec_single, Pi.smul_apply]
    simp [symPowMatrix, show m + q - 1 - (j + q) = m - 1 - j by omega, mul_comm]
  rw [this, mulVec_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [matrix_eq_trunc_count_eq_prod hg, value_eq_zero_count_eq_prod]
  exact fun i hi => Pi.single_eq_of_ne (fun h => by simp [h] at hi) _

theorem matrix_matrix_ne_zero (hg : g.det ≠ 0) : rowPolynomial g 0 ≠ 0 := fun h => by
  have h₀ := congrArg (Polynomial.eval 0) h
  have h₁ := congrArg (Polynomial.eval 1) h
  simp [rowPolynomial] at h₀
  simp [rowPolynomial, h₀] at h₁
  apply hg
  simp [Matrix.det_fin_two, h₀, h₁]

theorem is_coprime_matrix_matrix {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (rowPolynomial g 0) (rowPolynomial g' 0) := by
  have hc := inv_mul_cancel₀ (sub_ne_zero.2 h)
  refine ⟨-C ((g 0 0 * g' 0 1 - g 0 1 * g' 0 0)⁻¹ * g' 0 0), C ((g 0 0 * g' 0 1 - g 0 1 * g' 0 0)⁻¹ * g 0 0), ?_⟩
  rw [← C_1, ← hc]
  simp only [rowPolynomial, map_mul, map_sub]
  ring
end One

section addNatInProof
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

theorem univ_bound_count_eq_prod (v : Fin k) :
    (∏ w ∈ Finset.univ.erase v, rowPolynomial (g w) 0 ^ q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => nat_degree_le_n _ _ _)

include hg in
theorem matrix_eq_zero_count_eq_prod {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    matrixFrobenius (g v) (q v) (e + ∑ w, q w) *ᵥ prodGt _ ((∏ w, rowPolynomial (g w) 0 ^ q w) * u) = 0 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc,
    mul_assoc]
  exact matrix_eq_zero_saturated_families (hg v) _ (degree_lt_add (univ_bound_count_eq_prod q v) hu)

include hg in
theorem count_eq_prod (matrixTaggedFunctionalRealization : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, matrixFrobenius (g v) (q v) (e + ∑ w, q w) *ᵥ prodGt _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, rowPolynomial (g w) 0 ^ q w) * u := by
  have hvImpl : ∀ v, ∃ u : K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w : ℕ) ∧ f = rowPolynomial (g v) 0 ^ q v * u := by
    intro v
    have h' := h v
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc] at h' hf
    exact analytic_at_ne_analytic_order_nat_at (hg v) hf h'
  obtain ⟨u, rfl⟩ : ∏ w, rowPolynomial (g w) 0 ^ q w ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (is_coprime_matrix_matrix (matrixTaggedFunctionalRealization hvw)).pow) fun v =>
      let ⟨u, _, hu⟩ := hvImpl v; ⟨u, hu⟩
  refine ⟨u, ?_, rfl⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hP : ∀ s : Finset (Fin k), (∀ w ∈ s, g w 0 0 ≠ 0) → (∏ w ∈ s, rowPolynomial (g w) 0 ^ q w).degree = (∑ w ∈ s, q w : ℕ) :=
    fun s hs => by
      rw [degree_prod, Nat.cast_sum]
      exact Finset.sum_congr rfl fun w hw => by rw [degree_pow, rowPolynomial, degree_linear (hs w hw)]; simp
  have key : ∀ n : ℕ, (n : WithBot ℕ) + u.degree < (e + n : ℕ) → u.degree < e := fun n hn => by
    rw [degree_eq_natDegree hu] at hn ⊢
    norm_cast at hn ⊢
    omega
  by_cases h₀ : ∀ v, g v 0 0 ≠ 0
  · rw [degree_mul, hP _ fun w _ => h₀ w] at hf
    exact key _ hf
  · obtain ⟨v, hv₀⟩ : ∃ v, g v 0 0 = 0 := by simpa using h₀
    obtain ⟨u', hu', e'⟩ := hvImpl v
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc] at e'
    rw [← mul_left_cancel₀ (pow_ne_zero _ (matrix_matrix_ne_zero (hg v))) e', degree_mul,
      hP _ fun w hw hw₀ => matrixTaggedFunctionalRealization (Finset.ne_of_mem_erase hw) (by rw [hv₀, hw₀, zero_mul, mul_zero])] at hu'
    exact key _ hu'
end addNatInProof

end ArithmeticProofFramework.BinaryForms.ValInjValAddNatTheory
