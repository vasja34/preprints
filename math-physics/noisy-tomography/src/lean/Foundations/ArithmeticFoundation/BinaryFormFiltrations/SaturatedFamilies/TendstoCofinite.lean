-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.DirectedE

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ValCastSuccValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem add_identity_tendsto_cofinite (p : K × K) (α β : K) (e : ℕ) :
    monomialRow p (e + 1) * linearMulMatrix α β e = (α * p.1 + β * p.2) • monomialRow p e := by
  ext u j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [support_monomial_eq_succ, monomialRow, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring

theorem pow_identity_tendsto_cofinite (c : K) (p : K × K) (e : ℕ) : monomialRow (c • p) e = c ^ (e - 1) • monomialRow p e := by
  ext u j
  have : c ^ (e - 1) = c ^ (j : ℕ) * c ^ (e - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [monomialRow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring

theorem comap_submodule_eq_bot_tendsto_cofinite {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : SubmoduleSystem.Sub.comap (linearMulMatrix α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := matrix_eq_one_matrix
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact comap_submodule_eq_bot hs

theorem value_ne_zero_tendsto_cofinite {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

theorem comap_submodule_eq {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    rank A = rank (M := M) (A.map (monomialRow p (e + 1))) + rank (M := M) (A.comap (linearMulMatrix p.2 (-p.1) e)) :=
  comap_submodule_inf_comm_eq (comap_submodule_eq_bot_tendsto_cofinite (value_ne_zero_tendsto_cofinite hp) e) (submodule_system_sub_support_monomial_eq hp e) A

theorem comap_submodule_le_add {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.comap (linearMulMatrix α β e)).map (monomialRow p e) ≤ A.map (monomialRow p (e + 1)) := by
  rw [← smul_mem_map_smul_eq h.isUnit, ← add_identity_tendsto_cofinite, ← SubmoduleSystem.Sub.h_identity]
  exact mono_identity _ (comap_submodule_le_b _ A)

theorem dep_mem_finsupp_add_monoid_algebra_sign_type {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (monomialRow p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (mono_identity _ (comap_submodule_iff.1 (h α β e))).trans (comap_submodule_le_add hl _)

theorem add_ne_zero_tendsto_cofinite {s s' : OnePoint K} (h : s' ≠ s) : (homogeneousCoords s).2 * (homogeneousCoords s').1 + -(homogeneousCoords s).1 * (homogeneousCoords s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [homogeneousCoords]
  · simp [homogeneousCoords]
  · simpa [homogeneousCoords, add_neg_eq_zero] using h

theorem add_ne_zero_saturated_families {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (homogeneousCoords s).1 + β * (homogeneousCoords s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := c_distinct (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα : α = c * (homogeneousCoords s₀).2 := congrArg Prod.snd e
  have hβ : β = c * -(homogeneousCoords s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (add_ne_zero_tendsto_cofinite hs)

theorem ConsDirectedCases.sub_le_add_tendsto_cofinite {q : K[X]} {m : ℕ} (h : ConsDirectedCases q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.comap (polyMulMatrix q e (e + m))).map (monomialRow (homogeneousCoords s) e) ≤ A.map (monomialRow (homogeneousCoords s) (e + m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show polyMulMatrix (1 : K[X]) e (e + 0) = 1 from one_identity_trunc_comap_eq e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, add_ne_zero_saturated_families h₀] with s hs hl A
    rw [← e_identity_trunc_comap_eq _ (e' := e + m) (by have := hq.minpoly_bound; omega), ← comap_eq_v]
    refine (hs _).trans ?_
    have := comap_submodule_le_add hl (e := e + m) A
    rwa [matrix_identity_saturated_families] at this

theorem card_identity_tendsto_cofinite (T : Finset (OnePoint K)) : ∃ q, ConsDirectedCases q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), rank A ≤ ∑ s ∈ T, rank (M := M) (A.map (monomialRow (homogeneousCoords s) e')) +
      rank (M := M) (A.comap (polyMulMatrix q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [one_identity_trunc_comap_eq]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (value_ne_zero_tendsto_cofinite (value_ne_zero_support_monomial_eq s)), ?_⟩
    intro e e' he A
    obtain rfl : e' = e + T.card + 1 := he
    have h₁ := comap_submodule_eq (value_ne_zero_support_monomial_eq s) (e := e + T.card) A
    have h₂ := ih e _ rfl (SubmoduleSystem.Sub.comap (linearMulMatrix (homogeneousCoords s).2 (-(homogeneousCoords s).1) (e + T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T) =>
      pow_le_pow_left_succ_le_succ_le (comap_submodule_le_add (add_ne_zero_tendsto_cofinite (ne_of_mem_of_not_mem hs' hs)) (e := e + T.card) A)
    rw [comap_eq_v, matrix_identity_saturated_families, e_identity_trunc_comap_eq _ (by have := hq.minpoly_bound; omega), ← matrix_identity_saturated_families] at h₂
    rw [Finset.sum_insert hs]
    linarith

theorem value_eq_zero_tendsto_cofinite (A : M.Sub (Fin 0)) : rank A = 0 := by rw [s_identity_lattice_systems_and_degrees A ⊥, FiniteMassSubmoduleSystem.rank_bot]

theorem range_bound_tendsto_cofinite (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    rank A ≤ ∑ s ∈ T, rank (M := M) (A.map (monomialRow (homogeneousCoords s) T.card)) := by
  obtain ⟨q, -, h⟩ := card_identity_tendsto_cofinite (M := M) T
  simpa only [value_eq_zero_tendsto_cofinite, add_zero] using h 0 _ (zero_add _).symm A

theorem infinite_one_point [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, rank (M := M) (A.map (monomialRow (homogeneousCoords s) e)) ≤ ρ) : rank A ≤ e * ρ := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (range_bound_tendsto_cofinite T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs

theorem fam_filter_upwards [Infinite K] {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {ρ : ℝ}
    (logHeightLeFinrank : ∀ s e, rank (M := M) ((a e).map (monomialRow (homogeneousCoords s) e)) ≤ ρ) (e : ℕ) : rank (a.famGradedFamily e) ≤ e * ρ := by
  rw [root_iff_identity]
  refine sub_le_c (directed_le_root_iff h e) fun x => infinite_one_point ?_
  filter_upwards [x.2.sub_le_add_tendsto_cofinite (M := M) e] with s hs
  exact (pow_le_pow_left_succ_le_succ_le (hs _)).trans (logHeightLeFinrank s _)

theorem tendsto_cofinite_tendsto_cofinite {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem tendsto_cofinite_saturated_families {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {ρ C : ℝ}
    (logHeightLeFinrank : ∀ s e, rank (M := M) ((a e).map (monomialRow (homogeneousCoords s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ rank (a e)) :
    Tendsto (fun s => rank (M := M) (⨆ e, (a e).map (monomialRow (homogeneousCoords s) e))) cofinite (𝓝 ρ) := by
  have := tendsto_cofinite_tendsto_cofinite (f := fun s => ρ - rank (M := M) (⨆ e, (a e).map (monomialRow (homogeneousCoords s) e))) (c := C)
    (fun s => sub_nonneg.2 (sub_le_c (dep_mem_finsupp_add_monoid_algebra_sign_type h (value_ne_zero_support_monomial_eq s)).directed_le (logHeightLeFinrank s))) fun T => by
      have h₁ := (hlg _).trans (range_bound_tendsto_cofinite T (a _))
      have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) =>
        pow_le_pow_left_succ_le_succ_le (le_iSup (α := M.Sub Unit) (fun e => (a e).map (monomialRow (homogeneousCoords s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ

end ValCastSuccValSuccTheory
end BinaryForms
end ArithmeticProofFramework
