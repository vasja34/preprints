-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.MoveMulCarry

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory


section Sum
variable {A A' : Type} (s : Finset A) (y : A → PartitionPath MixedAlphabetIndex)

theorem infinite_place_identity_block_copies {ξ : ℝ} (hξ : 0 < ξ) : (PartitionPath.mprInProof s y).dilate ξ = PartitionPath.mprInProof s fun a => (y a).dilate ξ := by
  funext t
  simp only [PartitionPath.dilate, PartitionPath.mprInProof, div_le_iff₀ hξ, zero_mul]

theorem finsupp_eq_sum_exists_subalgebra_algebraic_independent (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) : (PartitionPath.mprInProof s y).move g = PartitionPath.mprInProof s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [PartitionPath.empty_eq_aeval_iff, PartitionPath.empty_eq_aeval_iff, PartitionPath.aeval_iff_identity_value_nonneg]
  | insert a s _ ih => rw [PartitionPath.insert_identity, PartitionPath.insert_identity, PartitionPath.move_add, ih]

theorem sup_congr_inf_congr_eq {s : Finset A} {y y' : A → PartitionPath MixedAlphabetIndex} (h : ∀ a ∈ s, y a = y' a) :
    PartitionPath.mprInProof s y = PartitionPath.mprInProof s y' := by
  funext t
  rw [PartitionPath.mprInProof, PartitionPath.mprInProof, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem union_identity_exists_subalgebra_algebraic_independent [DecidableEq A] (s' : Finset A) :
    PartitionPath.mprInProof (s ∪ s') y = (PartitionPath.mprInProof s y).add (PartitionPath.mprInProof s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [PartitionPath.mprInProof, PartitionPath.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem image_identity_exists_subalgebra_algebraic_independent [DecidableEq A'] (e : A → A') (y : A' → PartitionPath MixedAlphabetIndex) :
    PartitionPath.mprInProof (s.image e) y = PartitionPath.mprInProof s fun a => y (e a) := by
  funext t
  simp only [PartitionPath.mprInProof, sup_image, inf_image, Function.comp_def]

theorem range_identity_exists_subalgebra_algebraic_independent {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → PartitionPath MixedAlphabetIndex) :
    PartitionPath.mprInProof (s.sigma t) y = PartitionPath.mprInProof s fun a => PartitionPath.mprInProof (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [PartitionPath.mprInProof, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem ite_true_ite_false_gt (t : Finset A') (y : A × A' → PartitionPath MixedAlphabetIndex) :
    PartitionPath.mprInProof (s ×ˢ t) y = PartitionPath.mprInProof s fun a => PartitionPath.mprInProof t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [PartitionPath.mprInProof, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset MixedAlphabetIndex}

private theorem induction_on_empty_exists_subalgebra_algebraic_independent [DecidableEq A] (h : ∀ a ∈ s, (y a).IsFiltrationOn (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).IsFiltrationOn I → (PartitionPath.mprInProof s y).IsFiltrationOn I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (PartitionPath.bi_union_in_proof s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem norm_identity_partition_paths (h : ∀ a ∈ s, (y a).IsFiltrationOn (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (PartitionPath.mprInProof s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine induction_on_empty_exists_subalgebra_algebraic_independent h hd (p := fun s => (PartitionPath.mprInProof s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [PartitionPath.empty_eq_aeval_iff, (PartitionPath.IsFinitelySupportedFiltration.norm_eq_zero_iff ⟨∅, PartitionPath.aeval_iff_elim_inr⟩).2 rfl]
    simp
  · intro a s I I' ha on hcovInProof hd ih
    rw [PartitionPath.insert_identity, PartitionPath.norm_identity_partition_path_norm on hcovInProof hd, ih, sum_insert ha]

theorem matrix_identity_pos_move_add_data (W : PosMoveAddData) (h : ∀ a ∈ s, (y a).IsFiltrationOn (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.matrixBlockCopies (PartitionPath.mprInProof s y) = PartitionPath.mprInProof s fun a => W.matrixBlockCopies (y a) := by
  classical
  refine induction_on_empty_exists_subalgebra_algebraic_independent h hd (p := fun s => W.matrixBlockCopies (PartitionPath.mprInProof s y) = PartitionPath.mprInProof s fun a => W.matrixBlockCopies (y a)) ?_ ?_
  · rw [PartitionPath.empty_eq_aeval_iff, PartitionPath.empty_eq_aeval_iff, W.matrix_eq_zero_block_copies]
  · intro a s I I' _ on hcovInProof hd ih
    rw [PartitionPath.insert_identity, PartitionPath.insert_identity, W.matrix_identity_partition_paths on hcovInProof hd, ih]
end Sum

variable {m : ℕ}

structure MvPolynomialDenCondition (I : Fin m → Finset MixedAlphabetIndex) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex
  B : A → Finset MixedAlphabetIndex
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, NullConditionMoveCondition (φ a) (I (j a)) (B a)
  disjointSpan : (s : Set A).PairwiseDisjoint B

namespace MvPolynomialDenCondition
variable {I : Fin m → Finset MixedAlphabetIndex} {A A' : Type} (𝓕 : MvPolynomialDenCondition I A) {t : Finset A} {x : Fin m → PartitionPath MixedAlphabetIndex}

def matrixBlockCopies (t : Finset A) (x : Fin m → PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex :=
  PartitionPath.mprInProof t fun a => (𝓕.φ a (x (𝓕.j a))).dilate (𝓕.w a)

private theorem eval_iff_exists_subalgebra_algebraic_independent (hx : ∀ j, (x j).IsFiltrationOn (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).dilate (𝓕.w a)).IsFiltrationOn (𝓕.B a) := ((𝓕.copy a ha).move_in_proof (hx _)).dilate_of_pos (𝓕.pos a ha)

theorem matrix_bi_union (hx : ∀ j, (x j).IsFiltrationOn (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.matrixBlockCopies t x).IsFiltrationOn (t.biUnion 𝓕.B) :=
  PartitionPath.bi_union_in_proof t _ _ (fun _ ha => 𝓕.eval_iff_exists_subalgebra_algebraic_independent hx (ht ha)) (𝓕.disjointSpan.subset ht)

theorem matrix_eq_norm_exists_subalgebra_algebraic_independent (hx : ∀ j, (x j).IsFiltrationOn (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.matrixBlockCopies t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [matrixBlockCopies, norm_identity_partition_paths (fun _ ha => 𝓕.eval_iff_exists_subalgebra_algebraic_independent hx (ht ha)) (𝓕.disjointSpan.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [PartitionPath.IsFinitelySupportedFiltration.eval_iff_eq_norm ⟨_, (𝓕.copy a (ht ha)).move_in_proof (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem matrix_identity_exists_subalgebra_algebraic_independent [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → PartitionPath MixedAlphabetIndex) :
    𝓕.matrixBlockCopies 𝓕.s x = (𝓕.matrixBlockCopies t x).add (𝓕.matrixBlockCopies (𝓕.s \ t) x) := by
  rw [matrixBlockCopies, matrixBlockCopies, matrixBlockCopies, ← union_identity_exists_subalgebra_algebraic_independent, union_sdiff_of_subset ht]

theorem disjoint_bi_union [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.disjointSpan (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem move_identity_null_condition [DecidableEq A'] (𝓖 : MvPolynomialDenCondition I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, IsRenaming g ∧ ∀ x : Fin m → PartitionPath MixedAlphabetIndex, (∀ j, (x j).IsFiltrationOn (I j)) →
      (𝓕.matrixBlockCopies t x).move g = 𝓖.matrixBlockCopies (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, supportEqAlgebraMap, hg⟩ := move_identity_move_mul_carry (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.disjointSpan.subset ht) fun a ha b hb ne => 𝓖.disjointSpan (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, supportEqAlgebraMap, fun x hx => ?_⟩
  rw [matrixBlockCopies, matrixBlockCopies, finsupp_eq_sum_exists_subalgebra_algebraic_independent, image_identity_exists_subalgebra_algebraic_independent]
  exact sup_congr_inf_congr_eq fun a ha => by rw [PartitionPath.eval_iff_eq_move, hg a ha _ (hx _), hj a ha, hw a ha]
end MvPolynomialDenCondition

private theorem disjoint_image_exists_subalgebra_algebraic_independent {I I' : Finset MixedAlphabetIndex} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (MixedAlphabetIndex.supIdentity c)) (I'.image (MixedAlphabetIndex.supIdentity c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := MixedAlphabetIndex.sup_identity_iff e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : PosMoveAddData) (c : BlockCopies m) {x : Fin m → PartitionPath MixedAlphabetIndex}

theorem univ_gt_image : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (MixedAlphabetIndex.supIdentity a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact disjoint_image_exists_subalgebra_algebraic_independent (or_iff_not_imp_right.2 fun e => c.pairwise_disjoint_blocks fun e' => ne (Prod.ext e' (not_not.1 e)))

def sub_polynomial_matrix_congruence : MvPolynomialDenCondition c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := PartitionPath.mv_polynomial_iff_aeval_arithmetic_action a.2
  B a := (c.I a.1).image (MixedAlphabetIndex.supIdentity a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := image_sup_identity_move_mul_carry _ _
  disjointSpan := univ_gt_image W c

theorem matrix_identity_is_filtration_on (hx : ∀ j, (x j).IsFiltrationOn (c.I j)) :
    W.matrixBlockCopies (PartitionPath.listSum (List.ofFn x)) = (sub_polynomial_matrix_congruence W c).matrixBlockCopies (sub_polynomial_matrix_congruence W c).s x := by
  rw [PartitionPath.of_fn_eq_univ, matrix_identity_pos_move_add_data W (fun j _ => hx j) fun _ _ _ _ ne => c.pairwise_disjoint_blocks ne]
  exact (ite_true_ite_false_gt univ W.s fun a => ((x a.1).mv_polynomial_iff_aeval_arithmetic_action a.2).dilate (W.w a.2)).symm

theorem pairwise_disjoint_gt_image_exists_subalgebra_algebraic_independent (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (MixedAlphabetIndex.supIdentity a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine disjoint_image_exists_subalgebra_algebraic_independent (or_iff_not_imp_right.2 fun e => c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem value_pos_exists_subalgebra_algebraic_independent (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def existsSubalgebraAlgebraicIndependent : MvPolynomialDenCondition c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).mv_polynomial_iff_aeval_arithmetic_action a.2.2
  B a := (c.I' a.1 a.2.1).image (MixedAlphabetIndex.supIdentity a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (value_pos_exists_subalgebra_algebraic_independent c _)
  copy _ _ := (image_sup_identity_move_mul_carry _ _).comp (move_in_proof_move_mul_carry c _ _)
  disjointSpan := pairwise_disjoint_gt_image_exists_subalgebra_algebraic_independent c _

theorem matrix_identity_central_limit_models (hx : ∀ j, (x j).IsFiltrationOn (c.I j)) : W.matrixBlockCopies (c.pow x) = (existsSubalgebraAlgebraicIndependent W c).matrixBlockCopies (existsSubalgebraAlgebraicIndependent W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).IsFiltrationOn (c.I' j k) := fun j k => (move_in_proof_move_mul_carry c j k).move_in_proof (hx j)
  have disjointSpan : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have hPairwiseGtDisjoint : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [BlockCopies.pow, PartitionPath.of_fn_eq_univ]
  rw [matrix_identity_pos_move_add_data W (fun j _ => (PartitionPath.bi_union_in_proof _ _ _ (fun k _ => on j k) (disjointSpan j)).dilate_of_pos (value_pos_exists_subalgebra_algebraic_independent c j)) hPairwiseGtDisjoint]
  refine Eq.trans (sup_congr_inf_congr_eq fun j _ => ?_) (range_identity_exists_subalgebra_algebraic_independent _ _ _).symm
  rw [W.matrix_identity_block_copies (value_pos_exists_subalgebra_algebraic_independent c j), matrix_identity_pos_move_add_data W (fun k _ => on j k) (disjointSpan j), infinite_place_identity_block_copies _ _ (value_pos_exists_subalgebra_algebraic_independent c j),
    ite_true_ite_false_gt]
  refine sup_congr_inf_congr_eq fun k _ => ?_
  rw [PosMoveAddData.matrixBlockCopies, infinite_place_identity_block_copies _ _ (value_pos_exists_subalgebra_algebraic_independent c j)]
  exact sup_congr_inf_congr_eq fun n _ => by rw [PartitionPath.eval_iff_identity, mul_comm]; rfl

end ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
