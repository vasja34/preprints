-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixAddSubgroup
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → SubmoduleAddMonoidAlgebraFrame}

omit [Val] in
lemma sum_eq_add_val_left_ne_zero_of_mul (f : (Unit → F) → SubmoduleAddMonoidAlgebraFrame) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma add_gt_val_left_ne_zero_of_mul {p : (ι → F) → Prop} (h : HasSubmoduleBound s fun x => adjoinEqTop (p x)) : HasSubmoduleBound (10 * s + 11) fun x => adjoinEqTop (¬ p x) := by
  have v : CompCondition fun x : ι ⊕ Unit → F => x (.inr ()) := .exists_arithmetic_abelian_heights _
  refine (submodule_card (submodule_identity_sum_fin_eq_sum_range_extend_injective v (one_gt (s := 0)) ((HasSubmoduleBound.val v v v fun _ _ _ => -1).mul (submodule_gt_ring h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sum_eq_add_val_left_ne_zero_of_mul]
  by_cases q : p x <;> simp [q]

lemma sum_identity_val_left_ne_zero_of_mul [Fintype J] (f : J → SubmoduleAddMonoidAlgebraFrame) :
    ∑ e : J → F, adjoinEqTop (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * adjoinEqTop (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (adjoinEqTop p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (adjoinEqTop (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (one_identity_equivalence_loc rfl))
  · by_contra hNeInProof
    have h1 := prod_identity_indep (left_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof))
    obtain ⟨j, hj⟩ := not_forall.1 (prod_identity_indep (right_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof)))
    have hj := (a_identity_sparse_compaction _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [one_identity_equivalence_loc q, q, hj]
    · rw [value_eq_zero_convex_hull_perimeters q, h1 (j, k) (Ne.symm q) hj]
  · rw [one_identity_equivalence_loc, one_identity_equivalence_loc, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((one_identity_equivalence_loc rfl).symm.trans (h j))
    · exact fun q h1 h2 => value_eq_zero_convex_hull_perimeters fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma card_gt_sum_val_left_ne_zero_of_mul [Fintype J] {Φ : J → (ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, HasSubmoduleBound s (Φ j)) :
    HasSubmoduleBound (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, CompCondition fun x : ι ⊕ J → F => x (.inr j) := fun j => .exists_arithmetic_abelian_heights _
  refine (submodule_card (((submodule_gt fun q : J × J => submodule_gt_arg_comp (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (add_gt_val_left_ne_zero_of_mul (submodule_gt fun j => submodule_gt_arg_comp (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (submodule_gt_prod fun j => act_out_matrix _ _ _ _ (v j) (submodule_gt_ring (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact sum_identity_val_left_ne_zero_of_mul fun j => Φ j x

def SubgroupValLeftNeZeroOfMul (D i s : ℕ) (Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  HasSubmoduleBound s Φ ∧ ∀ y, CoeffSupportCondition i (i + 1) (Φ y) ∧ idealEqLog D (Φ y) ≤ 2 ^ (2 * s)

namespace SubgroupValLeftNeZeroOfMul
lemma mono (h : SubgroupValLeftNeZeroOfMul D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : SubgroupValLeftNeZeroOfMul D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma fderiv_bound {p : (ι → F) → Prop} (h : HasSubmoduleBound s fun x => adjoinEqTop (p x)) : SubgroupValLeftNeZeroOfMul D i s fun x => adjoinEqTop (p x) :=
  ⟨h, fun _ => ⟨(SignTypeExactsCondition.adjoin_eq_top _).ep_impl, (one_bound_add_monoid_algebra_sign_type _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : SubgroupValLeftNeZeroOfMul D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, CompCondition fun x => g x j) :
    SubgroupValLeftNeZeroOfMul D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : SubgroupValLeftNeZeroOfMul D i s Φ) (h' : SubgroupValLeftNeZeroOfMul D i s' Ψ) : SubgroupValLeftNeZeroOfMul D i (s + s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, mul_le_card.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (value_nonneg ..) (by positivity))⟩⟩
omit [Val] in
private lemma sum_le_pow_val_left_ne_zero_of_mul [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, idealEqLog D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : idealEqLog D (∑ j, f j) ≤ 2 ^ s' :=
  calc idealEqLog D (∑ j, f j) ≤ card J * 2 ^ s := (sum_bound_sum_product_formulas ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma mpr_in_proof [Fintype B] {Φ : (ι ⊕ B → F) → SubmoduleAddMonoidAlgebraFrame} (h : SubgroupValLeftNeZeroOfMul D i s Φ) :
    SubgroupValLeftNeZeroOfMul D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.mpr_in_proof, fun _ => ⟨CoeffSupportCondition.mpr_in_proof fun _ _ => (h.2 _).1,
    sum_le_pow_val_left_ne_zero_of_mul (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma x_gt_from_cols [Fintype J] {Φ : J → (ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, SubgroupValLeftNeZeroOfMul D i s (Φ j)) :
    SubgroupValLeftNeZeroOfMul D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨card_gt_sum_val_left_ne_zero_of_mul fun j => (h j).1, fun _ => ⟨CoeffSupportCondition.mpr_in_proof fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact sum_le_pow_val_left_ne_zero_of_mul (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end SubgroupValLeftNeZeroOfMul

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixAddSubgroup
