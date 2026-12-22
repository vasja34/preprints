-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.IntermediateFieldSubmoduleRangeData

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val]

variable {x w : ℕ} {J submoduleSubmonoidEnd T T' : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype T']
  {A : MatrixAddSubgroup x w} (IsOpenIsConnectedCondition : AddSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : IntermediateFieldMatrix x ↪ Fin w) (e : (Option (DEqAdd x) ⊕ IntermediateFieldFinInf x) ⊕ T ↪ T')

def RangeRenamingElimCondition : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F), RangeRenaming (fun j k => c (j, k)) →
  ∀ z y, IsOpenIsConnectedCondition κ (Sum.elim (Sum.elim c z) y) * prImpl y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * traceLePowTransfer y b

lemma inl_bound_range_renaming_elim_condition {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {π : J → J} (h : IsAlgebraicInlIdentityCondition c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have k' : ∀ a b : F, a ≠ b → a ≠ 1 → b = 1 := by decide
  have := card_filter_add_card_filter_not (s := univ.filter (b · = 1)) (c · (.inl false) = 1)
  have : #{j | b j = 1 ∧ ¬ c j (.inl false) = 1} ≤ #{j | b j = 1 ∧ c j (.inl false) = 1} := by
    refine card_le_card_of_injOn π (fun j o => ?_) fun i _ j _ o => by rw [← (h i).1, o, (h j).1]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at o ⊢
    exact ⟨e j ▸ o.1, k' _ _ ((h j).2.2 (not_not.1 fun n => cast_eq_one.2 (z j n) o.1)).1 o.2⟩
  simp only [wt, k, filter_filter] at *
  omega

variable {IsOpenIsConnectedCondition} {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {m : J → IntermediateFieldMatrix x → F} {Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F} {f₁ f₂ : Bool × DualNumber J x → F}
lemma IntermediateFieldSubmoduleRangeData.inl_le_card_range_renaming_elim_condition (h : IntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  have a : ∑ j, hvImpl (fun r => m j (.inl r)) ≤ 2 * ∑ b, wt fun j => f₁ (b, j) := by
    simp only [hvImpl, h.one, filter_identity_eq_inl, mul_sum]
    rw [sum_identity_matching_transfer fun j b => m j (.inl (.inl b))]
    exact sum_le_sum fun b _ => inl_bound_range_renaming_elim_condition (fderiv_identity_act_inr_condition c h.vandermondeEqProd) (fun j o => congrFun ((h.ok j).1 o) _)
      fun j => congrFun (h.eq j) _
  rw [← sum_identity_matching_transfer fun j r => m j (.inl r)]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (by simp) (Nat.mul_le_mul_left _ a)

lemma IntermediateFieldSubmoduleRangeData.inl_le_sum (h5 : RangeRenamingElimCondition IsOpenIsConnectedCondition) (h : IntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤ 2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, h₀⟩ := h.tr
  simp only [h.two, sum_identity_inl_inr, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun κ _ => le_trans (le_of_eq ?_) (sum_le_sum fun b _ =>
    h5 κ.2 _ (iff_range_renaming_matrix (L := Unit) (fderiv_identity_act_inr_condition c h.vandermondeEqProd) h.ok h.eq κ).1 _ _ (h₀ κ) b)
  simp only [sum_identity_to_ring_hom_eq_finrank, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  omega

lemma range_inclusion_eq_inl_range_renaming_elim_condition (z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F) : wt (fun j => rangeInclusion etaleLam em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [inl_identity_matching_transfer, submodule_membership_to_ring_hom_eq_finrank, submodule_membership_to_ring_hom_eq_finrank, Fintype.sum_option]
  rfl

lemma card_bound_range_renaming_elim_condition (h1 : ElimCondition A) (h5 : RangeRenamingElimCondition IsOpenIsConnectedCondition) {N : ℕ} (hN : card J ≤ N) {z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F}
    (h : pImpl A IsOpenIsConnectedCondition z * prImpl (rangeInclusion etaleLam em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, mvPolynomialIteFalseRify x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => rangeInclusion etaleLam em e z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
      ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) + wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := inl_gt_inr_intermediate_field_submodule_range_data IsOpenIsConnectedCondition etaleLam em e h1 h
  have b1_impl := L.inl_le_card_range_renaming_elim_condition
  have b2_impl := L.inl_le_sum h5
  have b3_impl := e_nn_real_le_mul fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have b4_impl : ((x + 2) * (N * w / (2 * (x + 2))) : ℝ) = N * w / 2 := by field_simp
  rw [range_inclusion_eq_inl_range_renaming_elim_condition, sum_add_distrib, ← Fintype.sum_prod_type' fun h κ =>
    mvPolynomialIteFalseRify x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true)))), b4_impl, sum_add_distrib (M := ℕ)]
  simp only [mvPolynomialIteFalseRify, sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, ← Nat.cast_sum, sum_const, card_univ,
    Fintype.card_bool, nsmul_eq_mul, Prod.mk.eta]
  generalize ∑ b, wt (fun j => z (.inl (.inr (.inr (b, j))))) = n₁ at *
  generalize ∑ b, wt (fun j => z (.inr (.inr (b, j)))) = n₂ at *
  rify at b1_impl b2_impl b3_impl hN
  push_cast
  have finsuppStrictBound : (0 : ℝ) ≤ w := w.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right b1_impl finsuppStrictBound, mul_le_mul_of_nonneg_right b3_impl finsuppStrictBound, mul_le_mul_of_nonneg_right hN finsuppStrictBound,
    mul_le_mul_of_nonneg_left b2_impl (show (0 : ℝ) ≤ (x + 2) * w by positivity),
    (by positivity : (0 : ℝ) ≤ x * w * n₁), (by positivity : (0 : ℝ) ≤ w * n₁), (by positivity : (0 : ℝ) ≤ N * w)]

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
