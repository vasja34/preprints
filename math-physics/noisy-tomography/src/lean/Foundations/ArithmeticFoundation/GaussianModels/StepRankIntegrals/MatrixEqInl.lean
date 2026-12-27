-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.GaussianRealSub
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.KroneckerMatrices
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.FromColsISupSumTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem subspace_rank_nonneg (A : M.Sub ρ) : 0 ≤ rank A := CompleteRankLattice.padic_val_rat_nonneg A
theorem pow_le_pow_left_succ_le_succ_le {A B : M.Sub ρ} (h : A ≤ B) : rank A ≤ rank B := strict_mono_rank.monotone h

theorem inf_le_inf_right_comap_submodule (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    rank (M := M) (A.map t) - rank (M := M) (B.map t) ≤ rank A - rank B := by
  have := pow_le_pow_left_succ_le_succ_le (inf_le_inf_right (comap t ⊥) h)
  linarith [rank_eq_rank_map_add_rank_inf_ker t A, rank_eq_rank_map_add_rank_inf_ker t B]

theorem sub_bound_matrix_eq_inl (t : Matrix ρ' ρ K) (A : M.Sub ρ) : rank (M := M) (A.map t) ≤ rank A := by
  simpa only [SubmoduleSystem.Sub.sub_eq_bot_submodule_system, FiniteMassSubmoduleSystem.rank_bot, sub_zero] using inf_le_inf_right_comap_submodule t (bot_le : ⊥ ≤ A)

theorem add_zero_matrix_eq_inl [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    rank (M := M) (A.map t) = rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A, comap_submodule_eq_bot h, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem rel_bound_finite_mass_submodule_system (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    RealValuedLattice.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ RealValuedLattice.rel A B :=
  (sub_le_sub_left (pow_le_pow_left_succ_le_succ_le (le_inf_inf_le_left_le t A B)) _).trans (inf_le_inf_right_comap_submodule t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem scalar_column_image_bound_matrix_eq_inl (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    columnImage (fun j => (v j i : K)) (U i) ≤ columnSpan v U := le_iSup (fun i => columnImage (fun j => (v j i : K)) (U i)) i

theorem s_bound_matrix_eq_inl {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, columnImage (fun j => (v j i : K)) (U i) ≤ S) : columnSpan v U ≤ S := iSup_le h

theorem monotone_in_proof_matrix_eq_inl (v : Matrix ρ κ ℤ) : Monotone (columnSpan (M := M) v) :=
  fun _ _ h => iSup_mono fun i => scalar_column_image_inclusion _ (h i)

theorem le_bot_iff_s_bound (v : Matrix ρ κ ℤ) : columnSpan (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (s_bound_matrix_eq_inl fun _ => (SubmoduleSystem.Sub.sub_eq_bot_submodule_system _).le)

theorem top_identity_matrix_eq_inl [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : columnSpan v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, hvImpl⟩ := h j
  refine scalar_column_image_bound_matrix_eq_inl v U i (scalar_column_image_iff.2 ⟨x j, hU ▸ x_mem_sub _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [hvImpl, e]

theorem top_identity_imp [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v) : columnSpan (M := M) v ⊤ = ⊤ :=
  top_identity_matrix_eq_inl fun j => (hvImpl j).imp fun _ h => ⟨rfl, h⟩

theorem mul_identity_matrix_eq_inl (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (columnSpan v U).map (intMatrixCast K p) = columnSpan (p * v) U := by
  refine ((galois_connection_sub_order_on_submodules (intMatrixCast K p)).l_iSup (f := fun i => columnImage (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [scalar_column_image_identity_order_on_submodules]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem matrix_eq_inl_step_rank_integrals (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    columnSpan (Matrix.fromCols v v') U = columnSpan v (fun i => U (.inl i)) ⊔ columnSpan v' fun i => U (.inr i) :=
  iSup_sum

theorem matrix_eq_bot_matrix_eq_inl (U : κ → M.Sub Unit) : columnSpan (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (s_bound_matrix_eq_inl fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := scalar_column_image_iff.1 hx
    exact sub_iff_s_identity.2 (by funext j; simp))

theorem matrix_eq_mul_matrix_eq_inl {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : columnImage (fun j => q * w j) U = columnImage w U :=
  smul_mem_map_smul_eq hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem rel_bound_matrix_eq_inl (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    RealValuedLattice.rel (columnSpan v U) (columnSpan v V) ≤ ∑ i, RealValuedLattice.rel (U i) (V i) := by
  rw [columnSpan, ← Finset.sup_univ_eq_iSup]
  exact (RealValuedLattice.rel_bound_finite_mass_systems _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (RealValuedLattice.rel_bound _ (scalar_column_image_bound_matrix_eq_inl v V i)).trans (rel_bound_finite_mass_submodule_system _ _ _))

theorem sub_le_rel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    rank (columnSpan v U) - rank (columnSpan v V) ≤ ∑ i, RealValuedLattice.rel (U i) (V i) :=
  (sub_le_sub_left (pow_le_pow_left_succ_le_succ_le inf_le_right) _).trans (rel_bound_matrix_eq_inl v U V)

theorem sub_le_sum_matrix_eq_inl (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    rank (columnSpan v U) - rank (columnSpan v V) ≤ ∑ i, (rank (U i) - rank (V i)) := by
  refine (sub_le_rel v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [RealValuedLattice.rel, inf_eq_right.2 (h i)]
  rfl

theorem matrix_eq_sum_matrix_eq_inl [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    rank (columnSpan (1 : Matrix ρ ρ ℤ) U) = ∑ j, rank (U j) := by
  have up := sub_le_sum_matrix_eq_inl (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := sub_le_sum_matrix_eq_inl (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [top_identity_imp fun j => ⟨j, fun j' => Matrix.one_apply⟩, rank_top_eq_card_mul_mass] at low
  simp only [le_bot_iff_s_bound, Pi.bot_apply, FiniteMassSubmoduleSystem.rank_bot, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [FiniteMassSubmoduleSystem.mass] at low
  linarith

omit [Fintype κ'] in
theorem mul_bound_in_proof_matrix_eq_inl (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : columnSpan (v * q) U' ≤ columnSpan v U := by
  refine s_bound_matrix_eq_inl fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := scalar_column_image_iff.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (scalar_column_image_bound_matrix_eq_inl v U i (scalar_column_image_iff.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem matrix_identity_matrix_eq_inl (V : κ → M.Sub Unit) :
    rank (columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = rank (columnSpan v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← mul_identity_matrix_eq_inl]
  refine add_zero_matrix_eq_inl (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem inl_le_matrix : rank (columnSpan v fun i => U (.inl i)) + rank (columnSpan v' fun i => U (.inr i)) ≤
    rank (columnSpan (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (columnSpan (Matrix.fromBlocks v w 0 v') U).map (intMatrixCast K p) = columnSpan v' fun i => U (.inr i) := by
    rw [mul_identity_matrix_eq_inl, Matrix.fromCols_mul_fromBlocks, matrix_eq_inl_step_rank_integrals]
    simp [matrix_eq_bot_matrix_eq_inl]
  have ker : columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      columnSpan (Matrix.fromBlocks v w 0 v') U ⊓ comap (intMatrixCast K p) ⊥ := by
    refine le_inf ?_ (comap_submodule_iff.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrix_eq_inl_step_rank_integrals]
      exact le_sup_left
    · rw [mul_identity_matrix_eq_inl, Matrix.fromCols_mul_fromRows]
      simp [matrix_eq_bot_matrix_eq_inl]
  rw [rank_eq_rank_map_add_rank_inf_ker (intMatrixCast K p) (columnSpan (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← matrix_identity_matrix_eq_inl (ρ' := ρ') v]
  exact add_le_add le_rfl (pow_le_pow_left_succ_le_succ_le ker)

theorem matrix_eq_inl_direct_sum : rank (columnSpan (Matrix.fromBlocks v 0 0 v') U) =
    rank (columnSpan v fun i => U (.inl i)) + rank (columnSpan v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (inl_le_matrix v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrix_eq_inl_step_rank_integrals, e, e', ← mul_identity_matrix_eq_inl, ← mul_identity_matrix_eq_inl]
  refine le_trans (le_add_of_nonneg_right (subspace_rank_nonneg _)) ((rank_sup_add_rank_inf _ _).trans_le ?_)
  exact add_le_add (sub_bound_matrix_eq_inl _ _) (sub_bound_matrix_eq_inl _ _)
end Blocks

end ArithmeticProofFramework.FromColsISupSumTheory
