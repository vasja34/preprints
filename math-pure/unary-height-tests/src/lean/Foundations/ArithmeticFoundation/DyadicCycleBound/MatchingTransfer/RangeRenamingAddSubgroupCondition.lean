-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.HcoordEach

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : AddMonoidAlgebraData} {J submoduleSubmonoidEnd T : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T]
  (A : MatrixAddSubgroup x w) (IsOpenIsConnectedCondition : AddSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : IntermediateFieldMatrix x ↪ Fin w) (c : J → Bool ⊕ submoduleSubmonoidEnd → F)
  (y : J → AddSubgroupInProof x w → F) (t : J → Bool × AddSubgroupInProof x w → F)

def polynomialRangeRenamingAddSubgroupCondition (u : J → MatrixMatchingTransfer x w → F) (σ : J → SubmoduleElimComp x w → F) : SubmoduleAddMonoidAlgebraFrame := ∏ j, existsMatrixTrace A (c j) (u j) (σ j) (y j) (t j)
def injInjectiveCatData (u : J → MatrixMatchingTransfer x w → F) (σ : J → SubmoduleElimComp x w → F) (Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  polynomialRangeRenamingAddSubgroupCondition A c y t u σ * ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c (fun j k => u j (.inl k)) σ κ (Y κ)
def isLeftCondition (u : J → MatrixMatchingTransfer x w → F) (Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F) : SubmoduleAddMonoidAlgebraFrame := (∏ o, prImpl (finiteDimensionalNeIsIntegral etaleLam em c u o)) * ∏ κ, prImpl (Y κ)
def RangeRenamingAddSubgroupCondition (D i : ℕ) (p : AddMonoidAlgebraData) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F),
  RangeRenaming (fun j k => c (j, k)) → FilterExpConditionFibreNofun D i p u m
    (fun z : J × AddSubgroupInProof κ w → F => adjoinEqTop (∀ a b, InlInrCondition (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => IsOpenIsConnectedCondition κ (Sum.elim (Sum.elim c z) y) * prImpl y) fun _ y => traceLePowTransfer y

variable {A c y t}
lemma value_eq_zero_range_renaming_add_subgroup_condition (h1 : ElimCondition A) {u σ} (h : polynomialRangeRenamingAddSubgroupCondition A c y t u σ ≠ 0) (j : J) :
    ActInrCondition (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  value_eq_zero_range h1 (prod_ne_zero_iff.1 h j (mem_univ _))

lemma etale_lam_eq_range_renaming (h1 : ElimCondition A) (u σ Y) : injInjectiveCatData A IsOpenIsConnectedCondition c y t u σ Y * isLeftCondition etaleLam em c u Y =
    adjoinEqTop (RangeRenaming c ∧ ∀ j, u j = u (fderivIdentityInl c j)) * polynomialRangeRenamingAddSubgroupCondition A c y t u σ *
      ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c (fun j k => u j (.inl k)) σ κ (Y κ) * prImpl (Y κ) := by
  by_cases z : polynomialRangeRenamingAddSubgroupCondition A c y t u σ = 0
  · simp [injInjectiveCatData, z]
  rw [injInjectiveCatData, isLeftCondition, etale_lam_eq_range_renaming_act_inr_condition etaleLam em fun j => ⟨(value_eq_zero_range_renaming_add_subgroup_condition h1 z j).1, (value_eq_zero_range_renaming_add_subgroup_condition h1 z j).2.1⟩, prod_mul_distrib]
  ring

lemma mul_le_r_range_renaming_add_subgroup_condition {a : SubmoduleAddMonoidAlgebraFrame} {r : ℝ} (h : idealEqLog D a ≤ r) (q : Prop) : idealEqLog D (a * adjoinEqTop q) ≤ r :=
  mul_le_card.trans ((mul_le_of_le_one_right (value_nonneg ..) (one_bound_add_monoid_algebra_sign_type q)).trans h)
lemma prod_le_card_slots_idle {I : Type} [Fintype I] {f : I → SubmoduleAddMonoidAlgebraFrame} {n : ℕ} (h : ∀ j, idealEqLog D (f j) ≤ 2 ^ n) :
    idealEqLog D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  (prod_bound ..).trans ((prod_le_prod₀ (fun _ _ => value_nonneg ..) fun j _ => h j).trans_eq (by
    rw [prod_const, card_univ, ← pow_mul, mul_comm]))

lemma polynomial_le_card_range_renaming_add_subgroup_condition (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    CoeffSupportCondition i (i + 1) (polynomialRangeRenamingAddSubgroupCondition A c y t u σ) ∧ idealEqLog D (polynomialRangeRenamingAddSubgroupCondition A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨CoeffSupportCondition.inl_mem_inr fun j _ => ?_, prod_le_card_slots_idle fun j => ?_⟩ <;> unfold existsMatrixTrace submoduleActInrCondition <;> split_ifs
  exacts [(hA ..).1, (hA ..).1.mul (SignTypeExactsCondition.adjoin_eq_top _).ep_impl, (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (SignTypeExactsCondition.adjoin_eq_top _).ep_impl, (hA ..).2,
    mul_le_r_range_renaming_add_subgroup_condition (hA ..).2 _, mul_le_r_range_renaming_add_subgroup_condition ((one_bound_add_monoid_algebra_sign_type _).trans (one_le_pow₀ one_le_two)) _]

lemma range_renaming_gt (h1 : ElimCondition A) (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (h3 : RangeRenamingAddSubgroupCondition IsOpenIsConnectedCondition D (i + 1) p u m) (U : J → MatrixMatchingTransfer x w → F) (σ : J → SubmoduleElimComp x w → F) :
    FilterExpConditionFibreNofun D (i + 1) p (card (IntermediateFieldFinInf x) * u) (card J * (2 * s) + card (IntermediateFieldFinInf x) * m)
      (fun _ : Unit => adjoinEqTop (RangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialRangeRenamingAddSubgroupCondition A c y t U σ * adjoinEqTop (∀ j, σ j = σ (fderivIdentityInl c j)))
      (fun _ (Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F) => adjoinEqTop (RangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialRangeRenamingAddSubgroupCondition A c y t U σ *
        ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c (fun j k => U j (.inl k)) σ κ (Y κ) * prImpl (Y κ)) fun _ Y b => ∑ κ, traceLePowTransfer (Y κ) b := by
  by_cases z : adjoinEqTop (RangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialRangeRenamingAddSubgroupCondition A c y t U σ = 0
  · exact const_aeval_iff (fun _ => by rw [z, zero_mul]) fun _ _ => by rw [z, zero_mul]
  obtain ⟨hvImpl, e⟩ := prod_identity_indep (left_ne_zero_of_mul z)
  have z := value_eq_zero_range_renaming_add_subgroup_condition h1 (right_ne_zero_of_mul z)
  have h := fderiv_identity_act_inr_condition c hvImpl
  have e' : ∀ j, (fun k => U j (.inl k)) = fun k => U (fderivIdentityInl c j) (.inl k) := fun j => by rw [← e j]
  have k := FilterExpConditionFibreNofun.inl_mem_inr fun κ : IntermediateFieldFinInf x => const_aeval_iff_gt
    (h3 κ.2 _ (iff_range_renaming_matrix (L := Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)
  refine (add_gt_mul_to_ring_hom_eq_finrank k (fun _ => adjoinEqTop (RangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialRangeRenamingAddSubgroupCondition A c y t U σ)
    (fun _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul ((polynomial_le_card_range_renaming_add_subgroup_condition hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (polynomialRangeRenamingAddSubgroupCondition A c y t U σ) _ ▸ mul_le_r_range_renaming_add_subgroup_condition (polynomial_le_card_range_renaming_add_subgroup_condition hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prod_identity, intermediate_field_iff_act_inr_condition h (fun j => (z j).1) (fun j => (z j).2.2) e']

lemma card_gt_sum (h1 : ElimCondition A) (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (h3 : RangeRenamingAddSubgroupCondition IsOpenIsConnectedCondition D (i + 1) p u m) (v : J → MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F) :
    FilterExpConditionFibreNofun D (i + 1) p (card (IntermediateFieldFinInf x) * u) (card J * (2 * s) + card (IntermediateFieldFinInf x) * m) (fun _ : Unit => hcoordEach A c y t v)
      (fun _ Y => injInjectiveCatData A IsOpenIsConnectedCondition c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        isLeftCondition etaleLam em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, traceLePowTransfer (Y κ) b := by
  have e : hcoordEach A c y t v = adjoinEqTop (RangeRenaming c ∧ ∀ j, (fun k => v j (.inl k)) = fun k => v (fderivIdentityInl c j) (.inl k)) *
      polynomialRangeRenamingAddSubgroupCondition A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      adjoinEqTop (∀ j, (fun k => v j (.inr k)) = fun k => v (fderivIdentityInl c j) (.inr k)) := by
    rw [mul_right_comm, mul_identity_tactic_sign_type, hcoordEach, ← mul_assoc, mul_identity_tactic_sign_type]
    refine congrArg (· * _) (propext_exacts_eq ?_)
    simp only [funext_iff, Sum.forall (α := MatrixMatchingTransfer x w), forall_and, and_assoc]
  simp only [e, etale_lam_eq_range_renaming IsOpenIsConnectedCondition etaleLam em h1]
  exact range_renaming_gt IsOpenIsConnectedCondition h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
