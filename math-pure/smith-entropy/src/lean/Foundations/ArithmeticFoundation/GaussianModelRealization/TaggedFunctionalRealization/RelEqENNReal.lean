-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Below

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PreorderWithTopTheory
open SubmoduleSystem SubmoduleSystem.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem matrix_identity_tagged_functional_realization [DecidableEq ρ] (V : M.Sub Unit) : isUnitGtElim (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := scalar_column_image_iff.1 hx
    exact aeval_mem_submodule_fix_sub.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => columnImage (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine scalar_column_image_iff.2 ⟨x i, aeval_mem_submodule_fix_sub.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem matrix_identity_rel_eq_enn_real [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = isUnitGtElim v U ⊔ V.pow ρ := by
  rw [← matrix_identity_tagged_functional_realization, isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem app_identity_rel_eq_enn_real {N : SubmoduleSystem.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (isUnitGtElim v U) = isUnitGtElim v fun i => ψ.app Unit (U i) := by
  simp only [isUnitGtElim, map_finset_sup, Function.comp_def, ψ.app_column_image]

variable {I : Type} {N : I → SubmoduleSystem.{u} R}

private theorem a_identity_rel_eq_enn_real {A : (productSubmodules N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (productSubmodules N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (productSubmodulesSub S) = S p) → π.app ρ A = S p) :
    A = productSubmodulesSub S := by
  obtain ⟨S', rfl⟩ := bijective_sub.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := exists_component_hom (N := N) p
  rw [← h p π hπ, hπ]

theorem a_identity_app_identity_gt_rel_eq_enn_real (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    isUnitGtElim v (fun i => productSubmodulesSub fun p => U p i) = productSubmodulesSub fun p => isUnitGtElim v (U p) :=
  a_identity_rel_eq_enn_real fun p π hπ => by simp only [app_identity_rel_eq_enn_real, hπ]

theorem a_identity_app_identity_gt (V : ∀ p, (N p).Sub Unit) : (productSubmodulesSub V).pow ρ = productSubmodulesSub fun p => (V p).pow ρ :=
  a_identity_rel_eq_enn_real fun p π hπ => by simp only [π.app_identity_measured_systems, hπ]
end Span

variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem submodule_eq_dep (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteMassSubmoduleSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, BelowInProof 𝓛 (l i)) →
      FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (withTopInProof τ 𝓛 n).surjective_eq_rel
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l sumAssocInProof hl => ?_⟩
  rw [← coe_sort_submatrix_identity_gt τ 𝓛 n sumAssocInProof hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [FiniteMassSubmoduleSystem.of_finite_sup_univ_eq_i_sup_eq, isUnitGtElim, sup_identity_order_on_submodules, Finset.sup_univ_eq_iSup]

theorem rel_eq_enn_real_finite_mass_submodule_system (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteMassSubmoduleSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (isUnitGtElim v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := submodule_eq_dep τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have logPos : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← matrix_identity_rel_eq_enn_real, ← τ.matrix_eq_card_aeval_iff_monotone φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := logPos (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [isUnitGtElim, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.value_eq_zero_aeval_iff_monotone, zero_add] at empty
  rw [FiniteMassSubmoduleSystem.rel_eq_enn_real_lattice_system, RealValuedLattice.rel_eq_sub_directed_partial_sups, FiniteMassSubmoduleSystem.sub_card_eq, FiniteMassSubmoduleSystem.sub_card_eq, empty]
  exact congrArg _ (sub_eq_of_eq_add (logPos v l hl))

end ArithmeticProofFramework.PreorderWithTopTheory
