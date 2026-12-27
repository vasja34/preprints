-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.RangeRenamingAddSubgroupCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J submoduleSubmonoidEnd T : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T]
  (A : MatrixAddSubgroup x w) (IsOpenIsConnectedCondition : AddSubgroupSubmodule J submoduleSubmonoidEnd T x w) (c : J → Bool ⊕ submoduleSubmonoidEnd → F)

abbrev CutOutInWeightElim (J submoduleSubmonoidEnd : Type) (x w : ℕ) := J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ AddSubgroupInProof x w) ⊕ Bool × J × AddSubgroupInProof x w
def CutOutInWeightElimCondition : Prop := ∀ h a m,
  CutOutInWeightImpl (Sum.elim (fun q : Bool × (AddSubgroupInProof x w ⊕ SubmoduleElimComp x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
          fun q : Bool × AddSubgroupInProof x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def mvPolynomialIteFalseRify (x w : ℕ) (α : J × InlTransfer (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def RangeRenamingCutOutInWeightCondition (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F), RangeRenaming (fun j k => c (j, k)) →
  ∀ α : J × InlTransfer (x + 1) → F, CutOutInWeightImpl (fun r : J × AddSubgroupInProof κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + mvPolynomialIteFalseRify x w α)
    fun z => ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (IsOpenIsConnectedCondition κ (Sum.elim (Sum.elim c z) y) * prImpl y)
def core (m : J → IntermediateFieldMatrix x → F) (α : IntermediateFieldFinInf x → J × InlTransfer (x + 1) → F) (z : CutOutInWeightElim J submoduleSubmonoidEnd x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ σ : J × SubmoduleElimComp x w → F, (∑ θ : J → DEqAdd x × Fin w → F, adjoinEqTop (∀ j, θ j = θ (fderivIdentityInl c j)) *
    polynomialRangeRenamingAddSubgroupCondition A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j => Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, adjoinEqTop (∀ j, Y (j, .inl (.inl true)) = α κ j) * (algebraicIndependentEqZero IsOpenIsConnectedCondition c m (fun j q => σ (j, q)) κ Y * prImpl Y)

lemma cut_out_in_weight_gt_ite_false_rify {Λ : Type} (sd : Λ → Bool) (r : Bool × AddSubgroupInProof x w → Λ) : CutOutInWeightImpl sd (x * w) fun z => submoduleActInrCondition fun q => z (r q) :=
  ((CutOutInWeightImpl.inl_mem_inr fun k => (CutOutInWeightImpl.cut_out_in_weight_gt (sd := sd) (r (false, k)) (r (true, k))).mono (b' := 1)
    (by split_ifs <;> norm_num)).mono (by simp)).congr fun z => (prod_identity _).symm

def topBoundIteFalseRify (h : Bool) : CutOutInWeightElim J submoduleSubmonoidEnd x w ⊕ J × SubmoduleElimComp x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1) && q.2.1 == h
def ncardCard (h : Bool) (m : IntermediateFieldMatrix x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def submoduleIteFalseRify (m : J → IntermediateFieldMatrix x → F) (z : CutOutInWeightElim J submoduleSubmonoidEnd x w ⊕ J × SubmoduleElimComp x w → F) (j : J) (θ : DEqAdd x × Fin w → F) : SubmoduleAddMonoidAlgebraFrame :=
  existsMatrixTrace A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A IsOpenIsConnectedCondition c} {π : J → J} {m : J → IntermediateFieldMatrix x → F}
lemma cut_out_in_weight_gt_submodule_ite_false_rify (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    CutOutInWeightImpl (topBoundIteFalseRify c h) (ncardCard h (m j) w) fun y => ∑ θ, submoduleIteFalseRify A c m y j θ := by
  refine (((CutOutInWeightImpl.inl_mem_inr fun q => CutOutInWeightImpl.det_log (T := fun y => adjoinEqTop (y (.inr (j, q)) = 0)) _ fun y y' e => by
    rw [e _ rfl]).mul (cut_out_in_weight_gt_ite_false_rify (topBoundIteFalseRify c h) fun q => .inl (.inr (q.1, j, q.2)))).mono
    (by simp [ncardCard, z])).congr fun y => ?_
  have e : ∀ θ : DEqAdd x × Fin w → F, Sum.elim (0 : IntermediateFieldMatrix x → F) θ = 0 ↔ θ = 0 := by simp [funext_iff]
  simp only [submoduleIteFalseRify, existsMatrixTrace, a, z, ite_false, e, ← mul_identity_tactic_sign_type, mul_assoc, sum_identity_bool, prod_identity,
    funext_iff (g := (0 : SubmoduleElimComp x w → F)), Pi.zero_apply]

lemma cut_out_in_weight_gt_submodule (h0 : ElimActCondition A) (h2 : CutOutInWeightElimCondition A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    CutOutInWeightImpl (topBoundIteFalseRify c h) (ncardCard h (m j) w + ncardCard h (m j') w) fun y => ∑ θ, submoduleIteFalseRify A c m y j θ * submoduleIteFalseRify A c m y j' θ := by
  refine ((((h2 h (m j ∘ .inl) (m j ∘ .inr)).support_eq_algebra_map (flagCutOutInWeight := topBoundIteFalseRify c h) (Sum.elim (fun p => p.2.elim
    (fun i => .inl (.inl (cond p.1 j' j, .inr i))) fun q => .inr (cond p.1 j' j, q))
    fun q => .inl (.inr (q.1, j, q.2))) (by rintro (⟨_ | _, _ | _⟩ | _) <;> simp [topBoundIteFalseRify, k])).mul
    (cut_out_in_weight_gt_ite_false_rify (topBoundIteFalseRify c h) fun q => .inl (.inr (q.1, j', q.2)))).mono
    (by simp only [ncardCard, ← e, Function.comp_def]; linarith)).congr fun y => ?_
  simp only [submoduleIteFalseRify, existsMatrixTrace, k, ite_true, ite_false, ← e, Sum.elim_comp_inl_inr, Fintype.prod_bool, sum_mul, ← mul_assoc,
    mul_comm (A true _) (A false _)]
  refine sum_congr rfl fun θ _ => ?_
  rw [h0 _ _ _ fun q => y (.inl (.inr (q.1, j, q.2)))]
  congr 5 <;> ext (_ | _) <;> rfl

lemma cut_out_in_weight_gt_inl_ite_false_rify (h3 : RangeRenamingCutOutInWeightCondition IsOpenIsConnectedCondition γ) (h : Bool) (κ : IntermediateFieldFinInf x) (v : RangeRenaming fun j k => matrixActInrCondition c (fun j => m j (.inr κ)) (j, k))
    (α : J × InlTransfer (x + 1) → F) : CutOutInWeightImpl (topBoundIteFalseRify c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + mvPolynomialIteFalseRify x w α else 0)
      fun y => ∑ Y, adjoinEqTop (∀ j, Y (j, .inl (.inl true)) = α j) * (algebraicIndependentEqZero IsOpenIsConnectedCondition c m (fun j q => y (.inr (j, q))) κ Y * prImpl Y) := by
  split_ifs with e
  · exact (h3 κ.2 _ v α).support_eq_algebra_map (flagCutOutInWeight := topBoundIteFalseRify c h) (fun p => .inr (p.1, κ.1, ⟨κ.2, p.2⟩)) fun p => by
      simp [topBoundIteFalseRify, e, matrixActInrCondition]
  · refine CutOutInWeightImpl.det_log false fun y y' o => ?_
    have : ∀ q : J × AddSubgroupInProof κ.2 w, y (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) = y' (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) := fun q =>
      o _ (by simp [topBoundIteFalseRify, e])
    simp only [algebraicIndependentEqZero, this]

lemma ncard_card_le_card (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, ncardCard h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have b2_impl : ∑ κ, wt (fun j => m j (.inr (h, κ))) ≤ card J := by
    rw [← sum_identity_matching_transfer fun j κ => m j (.inr (h, κ))]
    simpa using sum_le_sum fun j (_ : j ∈ univ) => z j
  have b3_impl : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w) =
      ∑ j, ∑ κ : Fin (x + 2), if m j (.inr (h, κ)) = 1 then (κ.1 * w : ℝ) else 0 := by
    rw [sum_comm]; simp only [wt, ← sum_filter, sum_const, nsmul_eq_mul]
  rify at b2_impl
  simp only [ncardCard, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, b3_impl, sum_const,
    card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right b2_impl w.cast_nonneg]

lemma cut_out_in_weight_eq_card (h0 : ElimActCondition A) (h2 : CutOutInWeightElimCondition A) (h3 : RangeRenamingCutOutInWeightCondition IsOpenIsConnectedCondition γ) (v : RangeRenaming c) (z : ∀ j, ActInrCondition (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (fderivIdentityInl c j)) (α : IntermediateFieldFinInf x → J × InlTransfer (x + 1) → F) (h : Bool) :
    CutOutInWeightImpl (Sum.elim (fun _ => false) fun q : Bool × J × AddSubgroupInProof x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, mvPolynomialIteFalseRify x w (α (h, κ))) (core A IsOpenIsConnectedCondition c m α) := by
  have hi := fderiv_identity_act_inr_condition c v
  have one : ∀ j : {j // InlCondition c j}, CutOutInWeightImpl (topBoundIteFalseRify c h)
      (ncardCard h (m j) w + if fderivIdentityInl c j = j then 0 else ncardCard h (m (fderivIdentityInl c j)) w)
      fun y => ∑ θ, submoduleIteFalseRify A c m y j θ * if fderivIdentityInl c j = j then 1 else submoduleIteFalseRify A c m y (fderivIdentityInl c j) θ := fun ⟨j, a⟩ => by
    by_cases n : fderivIdentityInl c j = j
    · simpa only [n, ite_true, add_zero, mul_one] using cut_out_in_weight_gt_submodule_ite_false_rify h (inl_ne_one hi n) ((z j).1 (inl_ne_one hi n))
    · simpa only [n, ite_false] using cut_out_in_weight_gt_submodule h0 h2 h (inl_identity_act_inr_condition hi n a) (e j)
  refine ((CutOutInWeightImpl.mpr_in_proof _ ((CutOutInWeightImpl.inl_mem_inr one).mul (CutOutInWeightImpl.inl_mem_inr fun κ =>
    cut_out_in_weight_gt_inl_ite_false_rify h3 h κ (iff_range_renaming_matrix (L := Unit) hi z e κ).1 (α κ)))).mono ?_).congr fun y => sum_congr rfl fun σ _ => ?_
  · have := ncard_card_le_card (w := w) h fun j => (z j).2.1 h
    rw [← sum_pair (inl_condition_iff hi) fun j => ncardCard h (m j) w, Fintype.sum_prod_type_right]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [← card_eq_algebra_map (inl_condition_iff hi) fun j θ => submoduleIteFalseRify A c m (Sum.elim y σ) j θ]
    rfl

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
