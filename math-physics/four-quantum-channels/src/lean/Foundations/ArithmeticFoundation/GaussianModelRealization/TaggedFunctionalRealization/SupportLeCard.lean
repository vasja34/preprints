-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Reindex
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.AppIdentity
public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory
open SubmoduleSystem SubmoduleSystem.Sub

section lattice
variable (M : MeasuredSubmoduleSystem.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toSubmoduleSystem.Sub σ)

def relToRealSupportLeCard (X : M.toSubmoduleSystem.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toSubmoduleSystem.Sub σ}

theorem e_nn_real_to_real_mono_le_support_le_card (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : relToRealSupportLeCard M K X ≤ relToRealSupportLeCard M K Y :=
  ENNReal.toReal_mono hY (M.rel_bound_enn_real h K)

theorem add_identity_support_le_card (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    relToRealSupportLeCard M K (X ⊓ Y) = relToRealSupportLeCard M K X + relToRealSupportLeCard M K Y - relToRealSupportLeCard M K (X ⊔ Y) := by
  have fin {Z : M.toSubmoduleSystem.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.rel_bound_enn_real h K)
  have h := congrArg ENNReal.toReal (M.rel_identity_unit hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [relToRealSupportLeCard]
  linarith

theorem add_bound_support_le_card {a b c d : M.toSubmoduleSystem.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    relToRealSupportLeCard M K (a ⊓ c) + relToRealSupportLeCard M K (b ⊓ d) - relToRealSupportLeCard M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ relToRealSupportLeCard M K (a ⊓ d) := by
  have fin {Z : M.toSubmoduleSystem.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.rel_bound_enn_real (h.trans le_sup_left) K)
  have c_ne_pow := add_identity_support_le_card (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : relToRealSupportLeCard M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ relToRealSupportLeCard M K (a ⊓ d) :=
    e_nn_real_to_real_mono_le_support_le_card (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : relToRealSupportLeCard M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ relToRealSupportLeCard M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    e_nn_real_to_real_mono_le_support_le_card (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section det_ne_zero_trunc_comap_eq
variable {M : SubmoduleSystem.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem scalar_column_image_bound_tagged_functional_realization (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : columnImage (fun m => q m i) (U i) ≤ det_ne_zero_trunc_comap_eq q U :=
  le_sup (f := fun i => columnImage (fun m => q m i) (U i)) (mem_univ i)

theorem scalar_column_image_bound (v : σ → ℚ) (U : M.Sub Unit) : columnImage v U ≤ pow σ U := by
  simpa only [n_identity, columnImage] using arithmetic_action_sum_mem_le (Matrix.of fun i (_ : Unit) => v i) U

theorem matrix_identity_support_le_card [DecidableEq σ] (K : M.Sub Unit) : mvPolynomialIffEval (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [pow_eq_enn_real, mvPolynomialIffEval]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [selImpl, Matrix.one_apply, eq_comm]

theorem matrix_identity_preorder_block_theory [DecidableEq σ] (U : M.Sub Unit) : det_ne_zero_trunc_comap_eq (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (PreorderBlockTheory.matrix_identity_preorder_block_theory _).trans (matrix_identity_support_le_card U)
end det_ne_zero_trunc_comap_eq

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def isUnitGtElim (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := det_ne_zero_trunc_comap_eq v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem sum_range_le (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ isUnitGtElim ρ k a v := le_sup_right

theorem scalar_column_image_bound_support_le_card (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : columnImage (fun m => v m i) (ρ.U (a i)) ≤ isUnitGtElim ρ k a v :=
  (scalar_column_image_bound_tagged_functional_realization v (ρ.U ∘ a) i).trans le_sup_left

theorem atom_bound {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, columnImage (fun m => v m i) (ρ.U (a i)) ≤ T) : isUnitGtElim ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem rel_identity_support_le_card (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (isUnitGtElim ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [isUnitGtElim, ρ.M.rel_identity, ← matrix_identity_support_le_card]
  exact h

theorem rel_distinct_support_le_card (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (isUnitGtElim ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [rel_identity_support_le_card]
  exact ENNReal.coe_ne_top

theorem e_nn_real_to_real_gt (a : ι → C) (v : Matrix σ ι ℚ) :
    relToRealSupportLeCard ρ.M.toMeasuredSubmoduleSystem (pow σ (ρ.K k)) (isUnitGtElim ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (rel_identity_support_le_card ρ k a v)

theorem matrix_eq_inl (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    isUnitGtElim ρ k (Sum.elim a a') (Matrix.fromCols v v') = isUnitGtElim ρ k a v ⊔ isUnitGtElim ρ k a' v' := by
  rw [isUnitGtElim, Sum.comp_elim, PreorderBlockTheory.matrix_identity_function, sup_sup_distrib_right]
  rfl

theorem elim_identity_matrix (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    relToRealSupportLeCard ρ.M.toMeasuredSubmoduleSystem (pow σ (ρ.K k)) (isUnitGtElim ρ k a v ⊓ isUnitGtElim ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := rel_distinct_support_le_card ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [matrix_eq_inl] at hT
  rw [add_identity_support_le_card hT (sum_range_le ..) (sum_range_le ..) le_sup_left le_sup_right, ← matrix_eq_inl, e_nn_real_to_real_gt, e_nn_real_to_real_gt,
    e_nn_real_to_real_gt]

theorem matrix_identity_tagged_functional_realization [DecidableEq σ] (c : C) : isUnitGtElim ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [le_antisymm_sup_le_eq, ← matrix_identity_preorder_block_theory (ρ.U c)]
  rfl
end span

theorem card_identity_support_le_card {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.ackMembership k c := by
  obtain ⟨ρ⟩ := r.hcols_matrix
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← e_nn_real_to_real_gt ρ, matrix_identity_tagged_functional_realization, relToRealSupportLeCard, ρ.M.rel_eq_card, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [PreorderMatrixColTagData.ackMembership, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section supportLeCard
variable {C C' R : Type} {r : CardMonoCondition (C × C') R} (ρ : PreorderSubMonotoneTagData r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def supportLeCard (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  isUnitGtElim ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem le_sup_right_le_support_le_card (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ supportLeCard ρ k a v a' v' := le_sup_right

theorem scalar_column_image_bound_matrix (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    columnImage (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ supportLeCard ρ k a v a' v' :=
  scalar_column_image_bound_support_le_card ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem elim_identity_support_le_card (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    supportLeCard ρ k a v a' v' ⊔ supportLeCard ρ k b w a' v' = supportLeCard ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (atom_bound ρ k (sum_range_le ..) fun i => ?_) (atom_bound ρ k (sum_range_le ..) fun i => ?_))
    (atom_bound ρ k (le_sup_of_le_left (sum_range_le ..)) ?_)
  · exact scalar_column_image_bound_matrix ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact scalar_column_image_bound_matrix ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (scalar_column_image_bound_matrix ρ k a v a' v' i j)
    · exact le_sup_of_le_right (scalar_column_image_bound_matrix ρ k b w a' v' i j)

theorem elim_identity_tagged_functional_realization (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    supportLeCard ρ k a v a' v' ⊔ supportLeCard ρ k a v b' w' = supportLeCard ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (atom_bound ρ k (sum_range_le ..) fun i => ?_) (atom_bound ρ k (sum_range_le ..) fun i => ?_))
    (atom_bound ρ k (le_sup_of_le_left (sum_range_le ..)) ?_)
  · exact scalar_column_image_bound_matrix ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact scalar_column_image_bound_matrix ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (scalar_column_image_bound_matrix ρ k a v a' v' i j)
    · exact le_sup_of_le_right (scalar_column_image_bound_matrix ρ k a v b' w' i j)
end supportLeCard

theorem elim_le_add {C R : Type} (r : CardMonoCondition C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.TagMatrixCondition c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.hcols_matrix
  have high : isUnitGtElim ρ k (fun i => ⟨a i, 0⟩) v ≤ isUnitGtElim ρ k (fun i => ⟨a i, c⟩) v :=
    atom_bound ρ k (sum_range_le ..) fun i =>
      (scalar_column_image_inclusion _ (ρ.monotoneSymm (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (scalar_column_image_bound_support_le_card ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : isUnitGtElim ρ k (fun i => ⟨a i, 0⟩) v ≤ isUnitGtElim ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine atom_bound ρ k (sum_range_le ..) fun i => (scalar_column_image_bound ..).trans ?_
    rw [matrix_identity_tagged_functional_realization]
    simpa [PreorderSubMonotoneTagData.low] using span_bound_left (ι := σ) (ρ.low_bound_reindex (hc (a i)) 0 fun _ : Unit => k)
  have meet := e_nn_real_to_real_mono_le_support_le_card (le_inf high plain)
    (ne_top_of_le_ne_top (rel_distinct_support_le_card ρ k _ v) (ρ.M.rel_bound_enn_real inf_le_left _))
  rw [elim_identity_matrix, e_nn_real_to_real_gt] at meet
  linarith

end ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory
