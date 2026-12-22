-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.CardEqLinearMap
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

theorem rel_bound_tag_le_sup_of_le_left (M : MeasuredSubmoduleSystem.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toSubmoduleSystem.Sub μ} (hX : Z ≤ X ⊔ K)
    (hY : Z ≤ Y ⊔ K) : M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have h₁ : M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K) + M.rel Y K := by
    rw [← M.rel_identity Y K, ← M.rel_identity (X ⊔ K)]
    refine (M.rel_bound_enn_real (sup_le_sup le_sup_left le_sup_left) K).trans (M.rel_bound_trans _ _ _)
  have h₂ : M.rel X K = M.rel (X ⊔ K) (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_identity X K, ← M.rel_identity Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.rel_bound _ (sup_le hY le_sup_right)) _)) _

theorem x_le_y_tag_le_sup_of_le_left {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) : x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x - y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x - y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]

variable {C R C' R' : Type}

def TagMatrixConditionTagLeSupOfLeLeft (r₁ : CardMonoCondition C R) (r₂ : CardMonoCondition C' R') (r : CardMonoCondition (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']

def ElimMatrixConditionGaussianModels (r : CardMonoCondition C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (r.N (subMembership 0 fun _ => r₀) (Sum.elim (subMembership c a) (subMembership 0 fun _ : μ => c₀)) (Matrix.fromCols v 1) : ℝ) =
    (Real.exp c - 1) * r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) v + Fintype.card μ

def ElimMatrixConditionTagLeSupOfLeLeft (r : CardMonoCondition C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (subMembership (-c) b) (subMembership 0 fun _ : μ => r₀)) (subMembership 0 fun _ => c₀) (Matrix.fromRows v 1) : ℝ) =
    (Real.exp c - 1) * r.N (subMembership 0 b) (subMembership 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : CardMonoCondition C R} {r₂ : CardMonoCondition C' R'} {r : CardMonoCondition (C × C') (R × R')}

theorem TagMatrixConditionTagLeSupOfLeLeft.sub_membership (h : TagMatrixConditionTagLeSupOfLeLeft r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (b' : κ' → R') (a' : ι' → C')
    (m' : Matrix κ' ι' ℚ) :
    (r.N (subMembership 0 fun k : κ × κ' => (b k.1, b' k.2)) (subMembership 0 fun i : ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m') : ℝ) =
      r₁.N (subMembership 0 b) (subMembership 0 a) m * r₂.N (subMembership 0 b') (subMembership 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [TagReadTheory.subMembership, Tag.mul, add_zero]
  rfl

theorem sub_membership_eq_exp {r : CardMonoCondition C R} (hs : r.LocSubmoduleConditionScalarSubmoduleMaps) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (subMembership c a) m : ℝ) = Real.exp c * r.N b (subMembership 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [subMembership, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {tagTagLeSupOfLeLeft : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ) (v' : Matrix μ' ι' ℚ)
  (ρ : PreorderSubMonotoneTagData r)

omit [DecidableEq μ] in
theorem sub_membership_le_matrix_gaussian_models (hb' : ∀ u j, r.TagMatrixCondition (u, a' j) (u, tagTagLeSupOfLeLeft)) (h : ℝ) (k₀ : Tag (R × R')) :
    det_ne_zero_trunc_comap_eq (v ⊗ₖ v') (ρ.U ∘ subMembership h fun i => (a i.1, a' i.2)) ≤
      det_ne_zero_trunc_comap_eq (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ subMembership h fun i => (a i.1, tagTagLeSupOfLeLeft)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine b_bound_sum_smul_le _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e : j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, subMembership, e] using low_bound_sup_le_sup_left_le ρ (hb' (a i.1) i.2) h k₀

omit [DecidableEq μ'] in
theorem sub_membership_le_matrix_tag_le_sup_of_le_left (hb : ∀ i u', r.TagMatrixCondition (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    det_ne_zero_trunc_comap_eq (v ⊗ₖ v') (ρ.U ∘ subMembership h fun i => (a i.1, a' i.2)) ≤
      det_ne_zero_trunc_comap_eq ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ subMembership h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine b_bound_sum_smul_le _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e : j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, subMembership, e] using low_bound_sup_le_sup_left_le ρ (hb i.1 (a' i.2)) h k₀

def elimTagLeSupOfLeLeft (c₀ : C) (tagTagLeSupOfLeLeft : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) : (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, tagTagLeSupOfLeLeft)) fun i => (c₀, a' i.2)

theorem matrix_identity_tag_le_sup_of_le_left (h : ℝ) :
    det_ne_zero_trunc_comap_eq (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ subMembership h (elimTagLeSupOfLeLeft c₀ tagTagLeSupOfLeLeft a a' μ μ')) =
      det_ne_zero_trunc_comap_eq (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ subMembership h fun i => (a i.1, tagTagLeSupOfLeLeft)) ⊔
        det_ne_zero_trunc_comap_eq ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ subMembership h fun i => (c₀, a' i.2)) := by
  rw [← matrix_identity_function]
  congr 1
  funext i
  cases i <;> rfl

theorem matrix_le_sub_membership (h : ℝ) :
    det_ne_zero_trunc_comap_eq (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (subMembership h a) (subMembership 0 fun _ : μ => c₀) i.1).mul (Sum.elim (subMembership h a') (subMembership 0 fun _ : μ' => tagTagLeSupOfLeLeft) i.2)) ≤
      (det_ne_zero_trunc_comap_eq (v ⊗ₖ v') (ρ.U ∘ subMembership (h + h) fun i => (a i.1, a' i.2)) ⊔
        det_ne_zero_trunc_comap_eq (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ subMembership h (elimTagLeSupOfLeLeft c₀ tagTagLeSupOfLeLeft a a' μ μ'))) ⊔
        det_ne_zero_trunc_comap_eq ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ subMembership 0 fun _ => (c₀, tagTagLeSupOfLeLeft)) := by
  rw [matrix_identity_tag_le_sup_of_le_left]
  refine b_bound_left ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, subMembership, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (scalar_column_image_bound_tagged_functional_realization _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (scalar_column_image_bound_tagged_functional_realization _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (scalar_column_image_bound_tagged_functional_realization _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (scalar_column_image_bound_tagged_functional_realization _ _ (i, j)))
    exact le_rfl

variable {v v'}
theorem sub_membership_identity_gaussian_models (hs : r.LocSubmoduleConditionScalarSubmoduleMaps) (hm : TagMatrixConditionTagLeSupOfLeLeft r₁ r₂ r) (hp : ElimMatrixConditionGaussianModels r₁ c₀ r₀ a v) (hp' : ElimMatrixConditionGaussianModels r₂ tagTagLeSupOfLeLeft r₀' a' v')
    (hu : (r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 fun _ => tagTagLeSupOfLeLeft) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ i u', r.TagMatrixCondition (a i, u') (c₀, u')) (hb' : ∀ u j, r.TagMatrixCondition (u, a' j) (u, tagTagLeSupOfLeLeft)) :
    (r.N (subMembership 0 fun _ => (r₀, r₀')) (subMembership 0 (elimTagLeSupOfLeLeft c₀ tagTagLeSupOfLeLeft a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 a') v' -
        r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 a) v * r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 a') v' := by
  obtain ⟨ρ⟩ := r.hcols_matrix
  have hl : ∀ {ν : Type} [Fintype ν] (t : ν → Tag (C × C')) (q : Matrix (μ × μ') ν ℚ),
      ρ.M.rel (det_ne_zero_trunc_comap_eq q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (subMembership 0 fun _ => (r₀, r₀')) t q :=
    fun t q => rel_identity_card_eq_linear_map ρ t _ q
  have hD := hm.sub_membership (fun _ : μ => r₀) a v (fun _ : μ' => r₀') a' v'
  have hA := hm.sub_membership (fun _ : μ => r₀) a v (fun _ : μ' => r₀') (fun _ : μ' => tagTagLeSupOfLeLeft) 1
  have hB := hm.sub_membership (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') a' v'
  have hM := hm.sub_membership (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') (fun _ : μ' => tagTagLeSupOfLeLeft) 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := rel_bound_tag_le_sup_of_le_left ρ.M.toMeasuredSubmoduleSystem (sub_membership_le_matrix_gaussian_models v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (sub_membership_le_matrix_tag_le_sup_of_le_left v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← matrix_identity_tag_le_sup_of_le_left, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine x_le_y_tag_le_sup_of_le_left (c := Fintype.card μ * Fintype.card μ' -
      (Fintype.card μ - r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 a) v) *
        (Fintype.card μ' - r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 a') v')) fun c hc => ?_
    have h₁ : det_ne_zero_trunc_comap_eq (v ⊗ₖ v') (ρ.U ∘ subMembership c fun i => (a i.1, a' i.2)) ≤
        det_ne_zero_trunc_comap_eq (v ⊗ₖ v') (ρ.U ∘ subMembership (c + c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => mono_identity _ (ρ.monotoneSymm ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (sub_membership_le_matrix_gaussian_models (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (matrix_identity_tag_le_sup_of_le_left (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := rel_bound_tag_le_sup_of_le_left ρ.M.toMeasuredSubmoduleSystem h₁ h₂
    have h₄ := (ρ.M.rel_bound_enn_real (matrix_le_sub_membership (c₀ := c₀) (tagTagLeSupOfLeLeft := tagTagLeSupOfLeLeft) (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (rel_bound_tag_le_sup_of_le_left ρ.M.toMeasuredSubmoduleSystem bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (subMembership 0 fun _ : μ => r₀) (Sum.elim (subMembership c a) (subMembership 0 fun _ : μ => c₀)) (Matrix.fromCols v 1)
      (subMembership 0 fun _ : μ' => r₀') (Sum.elim (subMembership c a') (subMembership 0 fun _ : μ' => tagTagLeSupOfLeLeft)) (Matrix.fromCols v' 1)
    have e : (fun k : μ × μ' => (subMembership 0 (fun _ => r₀) k.1).mul (subMembership 0 (fun _ => r₀') k.2)) =
        subMembership 0 fun _ => (r₀, r₀') := by funext k; simp [subMembership, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, sub_membership_eq_exp hs _ _ _ c, sub_membership_eq_exp hs _ _ _ (c + c), sub_membership_eq_exp hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join

omit [Fintype ι] in
theorem tag_eq_sub_membership (h : ℝ) (a : ι → C) : Tag.existsCharZeroIsAlgClosed ∘ subMembership h a = subMembership (-h) a := rfl

theorem sub_membership_identity_card_mono_condition (r : CardMonoCondition C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.matrixGeneralLinearGroup.N (subMembership 0 b) (subMembership 0 a) m = r.N (subMembership 0 a) (subMembership 0 b) m.transpose := by
  rw [r.tag_identity, tag_eq_sub_membership, tag_eq_sub_membership, neg_zero]

theorem TagMatrixConditionTagLeSupOfLeLeft.matrix_general_linear_group (h : TagMatrixConditionTagLeSupOfLeLeft r₁ r₂ r) : TagMatrixConditionTagLeSupOfLeLeft r₁.matrixGeneralLinearGroup r₂.matrixGeneralLinearGroup r.matrixGeneralLinearGroup := fun b a m b' a' m' => by
  rw [r.tag_identity, r₁.tag_identity, r₂.tag_identity, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.existsCharZeroIsAlgClosed, Tag.mul, add_comm]

theorem ElimMatrixConditionTagLeSupOfLeLeft.matrix_general_linear_group {r : CardMonoCondition C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ} (h : ElimMatrixConditionTagLeSupOfLeLeft r c₀ r₀ b v) :
    ElimMatrixConditionGaussianModels r.matrixGeneralLinearGroup r₀ c₀ b v.transpose := fun c hc => by
  rw [sub_membership_identity_card_mono_condition, r.tag_identity, Sum.comp_elim, tag_eq_sub_membership, tag_eq_sub_membership, tag_eq_sub_membership, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]

theorem tag_elim {r : CardMonoCondition C R} {τ t₀ : R} (h : r.TagMatrixConditionTagPreorder τ t₀) : r.matrixGeneralLinearGroup.TagMatrixCondition τ t₀ := fun b a m c => by
  have e : ∀ τ : R, (Tag.existsCharZeroIsAlgClosed ∘ fun o : Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.existsCharZeroIsAlgClosed ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.tag_identity, r.tag_identity, e, e]
  exact h _ _ _ _

theorem sub_membership_identity_tag_le_sup_of_le_left {c₀ : C} {r₀ : R} {tagTagLeSupOfLeLeft : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'} {p : Matrix κ μ ℚ}
    {p' : Matrix κ' μ' ℚ} (hs : r.LocSubmoduleConditionScalarSubmoduleMaps) (hm : TagMatrixConditionTagLeSupOfLeLeft r₁ r₂ r) (hp : ElimMatrixConditionTagLeSupOfLeLeft r₁ c₀ r₀ b p)
    (hp' : ElimMatrixConditionTagLeSupOfLeLeft r₂ tagTagLeSupOfLeLeft r₀' b' p')
    (hu : (r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 fun _ => tagTagLeSupOfLeLeft) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ k τ', r.TagMatrixConditionTagPreorder (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.TagMatrixConditionTagPreorder (τ, b' k) (τ, r₀')) :
    (r.N (subMembership 0 (elimTagLeSupOfLeLeft r₀ r₀' b b' μ μ')) (subMembership 0 fun _ => (c₀, tagTagLeSupOfLeLeft))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (subMembership 0 b) (subMembership 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (subMembership 0 b') (subMembership 0 fun _ => tagTagLeSupOfLeLeft) p' -
        r₁.N (subMembership 0 b) (subMembership 0 fun _ => c₀) p * r₂.N (subMembership 0 b') (subMembership 0 fun _ => tagTagLeSupOfLeLeft) p' := by
  have h := sub_membership_identity_gaussian_models hs.matrix_general_linear_group hm.matrix_general_linear_group hp.matrix_general_linear_group hp'.matrix_general_linear_group (by rw [sub_membership_identity_card_mono_condition, Matrix.transpose_one, hu])
    (by rw [sub_membership_identity_card_mono_condition, Matrix.transpose_one, hu']) (fun k τ' => tag_elim (hb k τ')) fun τ k => tag_elim (hb' τ k)
  simpa only [sub_membership_identity_card_mono_condition, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

end ArithmeticProofFramework.FlatRealization.TagReadTheory
