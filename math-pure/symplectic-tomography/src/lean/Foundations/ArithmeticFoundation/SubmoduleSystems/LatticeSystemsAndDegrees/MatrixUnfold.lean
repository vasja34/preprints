-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
public import ArithmeticFoundation.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub

section PP
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem scalar_column_image_bound_support_le_card (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).columnImage (fun j => v j i) ≤ isUnitGtElim v U :=
  Finset.le_sup (f := fun i => (U i).columnImage fun j => v j i) (Finset.mem_univ i)

theorem atom_bound {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).columnImage (fun j => v j i) ≤ B) : isUnitGtElim v U ≤ B := Finset.sup_le fun i _ => h i

theorem i_sup_mono_le (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : isUnitGtElim v U ≤ isUnitGtElim v V :=
  atom_bound fun i => (scalar_column_image_inclusion _ (h i)).trans (scalar_column_image_bound_support_le_card v V i)

theorem matrix_eq_inl (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  refine le_antisymm (atom_bound ?_) (sup_le (atom_bound fun i => ?_) (atom_bound fun i => ?_))
  · rintro (i | i)
    · exact (scalar_column_image_bound_support_le_card v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (scalar_column_image_bound_support_le_card v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact scalar_column_image_bound_support_le_card (Matrix.fromCols v v') U (.inl i)
  · exact scalar_column_image_bound_support_le_card (Matrix.fromCols v v') U (.inr i)

theorem scalar_column_image_bound (v : ρ → R) (U : M.Sub Unit) : U.columnImage v ≤ U.pow ρ := by
  have h := arithmetic_action_sum_mem_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [n_identity] at h

theorem v_mem_submodule_matrix_unfold [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (isUnitGtElim (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : isUnitGtElim (1 : Matrix ρ ρ R) U ≤ (U j).comap (matrixKroneckerMatrices R fun _ => j) := atom_bound fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := scalar_column_image_iff.1 hy
      rw [comap_submodule_iff_kronecker_matrices]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact comap_submodule_iff_kronecker_matrices.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => scalar_column_image_bound_support_le_card 1 U i (scalar_column_image_iff.2 ⟨x i, h i, rfl⟩)

theorem matrix_identity_matrix_unfold [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    isUnitGtElim (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = isUnitGtElim 1 fun j => V ⊓ U j :=
  a_eq_b fun x => by
    simp only [iff_iff, v_mem_submodule_matrix_unfold, aeval_mem_submodule_fix_sub]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem matrix_mul_apply_scalar_column_image_le_s [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : GaussianRealCondition v) : ValuationSubringFintyCondition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_bound_matrix_unfold (A A' B : M.toSubmoduleSystem.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.rel_bound_lattice_systems_and_degrees A A' B)

theorem rel_bound_antitone_ioi_theory (v : Matrix ρ κ R) (U : κ → M.toSubmoduleSystem.Sub Unit) (B : M.toSubmoduleSystem.Sub ρ) :
    M.rel (isUnitGtElim v U) B ≤ ∑ i, M.rel ((U i).columnImage fun j => v j i) B := by
  classical
  unfold isUnitGtElim
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (rel_bound_matrix_unfold M _ _ _).trans (add_le_add le_rfl ih)

theorem range_eq_rel {A : ℕ → M.toSubmoduleSystem.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_eq_zero_rel_identity]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ρ : Type} [Fintype ρ]

theorem support_monomial_eq_matrix_matrix_unfold [DecidableEq ρ] (U : ρ → M.Sub Unit) : BinaryForms.piSubspace U = isUnitGtElim (1 : Matrix ρ ρ K) U := by
  have e : BinaryForms.piSubspace U = ⨅ j, (U j).comap (matrixKroneckerMatrices K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => v_mem_submodule_matrix_unfold.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact comap_submodule_iff_kronecker_matrices.1 (iInf_le (fun j => (U j).comap (matrixKroneckerMatrices K fun _ : Unit => j)) j hx)
  · exact comap_submodule_iff_kronecker_matrices.2 (v_mem_submodule_matrix_unfold.1 hx j)

theorem sub_bound_matrix_unfold {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    FiniteMassSubmoduleSystem.rank (B ⊔ C) - FiniteMassSubmoduleSystem.rank B ≤ FiniteMassSubmoduleSystem.rank (A ⊔ C) - FiniteMassSubmoduleSystem.rank A := by
  have h₁ := RealValuedLattice.rel_bound C h
  rwa [RealValuedLattice.rel_eq_sub_directed_partial_sups, RealValuedLattice.rel_eq_sub_directed_partial_sups, sup_comm C, sup_comm C] at h₁

theorem scalar_column_image_le_sub (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.columnImage v ≤ B) :
    FiniteMassSubmoduleSystem.rank (B ⊔ U'.columnImage v) - FiniteMassSubmoduleSystem.rank B ≤ FiniteMassSubmoduleSystem.rank U' - FiniteMassSubmoduleSystem.rank U := by
  refine (sub_bound_matrix_unfold hB _).trans ?_
  rw [sup_eq_right.2 (scalar_column_image_inclusion v h), ← FiniteMassSubmoduleSystem.rel_eq_sub (scalar_column_image_inclusion v h), ← FiniteMassSubmoduleSystem.rel_eq_sub h]
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.rel_distinct _ _) (M.toMeasuredSubmoduleSystem.rel_bound_finite_mass_submodule_system _ _ _)

theorem matrix_unfold [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim (1 : Matrix ρ ρ K) U) = ∑ j, FiniteMassSubmoduleSystem.rank (U j) := by
  unfold isUnitGtElim
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [FiniteMassSubmoduleSystem.rank_bot]
  | insert i s hi ih =>
    have hcol : FiniteMassSubmoduleSystem.rank (M := M) ((U i).columnImage fun j => (1 : Matrix ρ ρ K) j i) = FiniteMassSubmoduleSystem.rank (U i) := by
      have hs : matrixKroneckerMatrices K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [matrix_eq_submatrix]
      have := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [comap_submodule_eq_bot hs, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero] at this
      exact this.symm
    have hkerImpl : (s.sup fun k => (U k).columnImage fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).comap (matrixKroneckerMatrices K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := scalar_column_image_iff.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine comap_submodule_iff_kronecker_matrices.2 (Sub.sub_iff_s_identity.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).columnImage fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).columnImage fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := scalar_column_image_iff.1 hy.1
      have h₀ := congrFun (Sub.sub_iff_s_identity.1 (comap_submodule_iff_kronecker_matrices.1 (hkerImpl hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.sub_iff_s_identity.2 ?_
      funext
      simp [h₀]
    have hmodImpl := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (M := M) ((U i).columnImage fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).columnImage fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, FiniteMassSubmoduleSystem.rank_bot, add_zero, hcol, ih] at hmodImpl
    rw [Finset.sup_insert, Finset.sum_insert hi, hmodImpl]
end FiniteMassSubmoduleSystem

end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
