-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.Matrix

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ValCastSuccValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem comap_submodule_identity_directed_e (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    comap t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).comap t : M.Sub ι) := by
  refine CompleteRankLattice.monotone_directed_eq (L := M.Sub κ) (L' := M.Sub ι) (f := comap t) (fun _ _ => monotone_setoid t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, sub_card_eq, sub_card_eq, sub_card_eq, sub_card_eq, ← rel_eq_sub hxy,
    ← rel_eq_sub (monotone_setoid t hxy)]
  exact ENNReal.toReal_mono (rel_distinct _ _) (M.rel_bound_rel_identity t x y)

theorem sub_le_c {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, rank (A j) ≤ c) :
    rank (⨆ j, A j : M.Sub ι) ≤ c :=
  (CompleteRankLattice.is_lub_gt (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive ConsDirectedCases : K[X] → ℕ → Prop
  | one : ConsDirectedCases 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : ConsDirectedCases q m → ConsDirectedCases ((C α * X + C β) * q) (m + 1)

theorem ConsDirectedCases.minpoly_bound {q : K[X]} {m : ℕ} (h : ConsDirectedCases q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (nat_degree_le_one _ _) ih).trans_eq (add_comm _ _))

theorem ConsDirectedCases.mul {q q' : K[X]} {m m' : ℕ} (h : ConsDirectedCases q m) (h' : ConsDirectedCases q' m') : ConsDirectedCases (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem succ_prod_univ_succ {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    ConsDirectedCases (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using ConsDirectedCases.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem ConsDirectedCases.prod_identity_directed_e {q : K[X]} {m : ℕ} (h : ConsDirectedCases q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section CompatPerfectRingTheoryDirectedE
variable {a : GradedFamily M}

abbrev DirectedInProof (K : Type) [Field K] := {x : K[X] × ℕ // ConsDirectedCases x.1 x.2}

instance : Nonempty (DirectedInProof K) := ⟨⟨(1, 0), .one⟩⟩

def rootIffDirectedE (a : GradedFamily M) (e : ℕ) (x : DirectedInProof K) : M.Sub (Fin e) := (a (e + x.1.2)).comap (polyMulMatrix x.1.1 e (e + x.1.2))

theorem root_iff_identity (a : GradedFamily M) (e : ℕ) : a.famGradedFamily e = ⨆ x, rootIffDirectedE a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (rootIffDirectedE a e) ⟨(_, m), succ_prod_univ_succ l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.prod_identity_directed_e
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [rootIffDirectedE, hx]))

theorem comap_submodule_bound_directed_e {q : K[X]} {m e e' : ℕ} (h : ConsDirectedCases q m) (he : e' = e + m) :
    (a e').comap (polyMulMatrix q e e') ≤ a.famGradedFamily e := by
  subst he
  exact root_iff_identity a e ▸ le_iSup (rootIffDirectedE a e) ⟨(q, m), h⟩

theorem fam_bound_directed_e (a : GradedFamily M) (e : ℕ) : a e ≤ a.famGradedFamily e := by
  simpa [one_identity_trunc_comap_eq] using comap_submodule_bound_directed_e (a := a) (e := e) (e' := e) ConsDirectedCases.one rfl

theorem comap_submodule_le_e (h : a.FamIsSaturatedCondition) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').comap (polyMulMatrix q e e') ≤ (a e'').comap (polyMulMatrix (q' * q) e e'') := by
  rw [← e_identity_trunc_comap_eq q' hq, ← comap_eq_v]
  exact monotone_setoid _ (comap_submodule_iff.1 (eq_zero_or_pos_subsingleton_le h fun j hj => by omega))

theorem directed_le_root_iff (h : a.FamIsSaturatedCondition) (e : ℕ) : Directed (· ≤ ·) (rootIffDirectedE a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.minpoly_bound
  have d' := hq'.minpoly_bound
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, comap_submodule_le_e h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [rootIffDirectedE, mul_comm q' q] at *
    exact comap_submodule_le_e h (by omega) (by omega)

theorem is_saturated_directed_e (h : a.FamIsSaturatedCondition) : a.famGradedFamily.IsSaturated := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := nat_degree_le_one α β
    omega
  have lin : ConsDirectedCases (C α * X + C β) 1 := by simpa using ConsDirectedCases.one.cons h₀
  rw [root_iff_identity a (e + 1), comap_submodule_identity_directed_e _ (directed_le_root_iff h _)]
  simp only [rootIffDirectedE, comap_eq_v, matrix_identity_saturated_families, e_identity_trunc_comap_eq _ hl]
  refine le_antisymm (iSup_le fun x => comap_submodule_bound_directed_e (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [root_iff_identity]
  refine iSup_mono fun x => ?_
  have d := x.2.minpoly_bound
  have := nat_degree_le_one α β
  rw [mul_comm x.1.1]
  exact comap_submodule_le_e h (by omega) (by omega)

end CompatPerfectRingTheoryDirectedE

theorem univ_sub {J : Type} [Fintype J] (S : M.Sub Unit) : (piSubspace fun _ : J => S) = S.pow J :=
  a_eq_b fun x => (iff_equiv_identity _ x).trans aeval_mem_submodule_fix_sub.symm

theorem fam_gt_directed_e (S : M.Sub Unit) : GradedFamily.IsSaturated fun e => piSubspace fun _ : Fin e => S := fun α β e h₀ => by
  simp only [univ_sub]
  refine le_antisymm ?_ (comap_submodule_iff.1 (arithmetic_action_sum_mem_le _ S))
  obtain ⟨s, hs⟩ := matrix_eq_one_matrix
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc comap (linearMulMatrix α β e) (S.pow _) ≤ comap (linearMulMatrix α β e) (comap s (S.pow _)) :=
        monotone_setoid _ (comap_submodule_iff.1 (arithmetic_action_sum_mem_le s S))
    _ = S.pow _ := by rw [comap_eq_v, hs, SubmoduleSystem.Sub.comap_one]

theorem add_identity_directed_e (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    symPowMatrix g (e + 1) * linearMulMatrix α β e =
      linearMulMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * rowPolynomial g 0 + C β * rowPolynomial g 1 := by
    simp only [rowPolynomial, map_add, map_mul]
    ring
  rw [matrix_identity_saturated_families (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (mul_identity_trunc_comap_eq _ (nat_degree_lt_e g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [support_monomial_eq_succ, symPowMatrix, det_ne_zero_trunc_comap_eq, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (fun q : K[X] => q.coeff i) (by ring)

theorem matrix_eq_comap_submodule_directed_e (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) = A.comap (symPowMatrix (γ⁻¹ : GL (Fin 2) K) e) :=
  comap_submodule_identity (by rw [← matrix_identity_with_bot_homogenize, Units.inv_mul, matrix_eq_one_with_bot_homogenize])
    (by rw [← matrix_identity_with_bot_homogenize, Units.mul_inv, matrix_eq_one_with_bot_homogenize]) A

theorem fam_gt_comap_submodule (γ : GL (Fin 2) K) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated fun e => (a e).comap (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [comap_eq_v, add_identity_directed_e, ← comap_eq_v, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem fam_gt_matrix (γ : GL (Fin 2) K) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated fun e => (a e).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [matrix_eq_comap_submodule_directed_e] using fam_gt_comap_submodule γ⁻¹ h

end ValCastSuccValSuccTheory
end BinaryForms
end ArithmeticProofFramework
