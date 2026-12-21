-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.InlInr

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J submoduleSubmonoidEnd T T' : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype T']
  {A : MatrixAddSubgroup x w} (IsOpenIsConnectedCondition : AddSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : IntermediateFieldMatrix x ↪ Fin w) (e : (Option (DEqAdd x) ⊕ IntermediateFieldFinInf x) ⊕ T ↪ T')

def RangeRenamingElimConditionIntermediateFieldSubmoduleRangeData : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F), RangeRenaming (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, IsOpenIsConnectedCondition κ (Sum.elim (Sum.elim c z) y) * prImpl y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def subalgebraIdentityIntermediateFieldSubmoduleRangeData (m : J → IntermediateFieldMatrix x → F) (θ : J → DEqAdd x × Fin w → F) (σ : J × SubmoduleElimComp x w → F) (f : Bool × DualNumber J x → F) : SubmoduleMatrixInlInr J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def mvPolynomialMvPolynomialIntermediateFieldSubmoduleRangeData (Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F) (f : Bool × DualNumber J x → F) : SubmoduleMatrixMatchingTransfer J T x w → F := Sum.elim (fun q => Y q.1 q.2) f

lemma sum_eq_subalgebra_identity (G : (SubmoduleMatrixInlInr J x w → F) → SubmoduleAddMonoidAlgebraFrame) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (subalgebraIdentityIntermediateFieldSubmoduleRangeData m θ σ f) := by
  rw [sum_eq_elim]
  refine (sum_identity_tactic_sign_type fun v : J → MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [elim_gt_sum_product_formulas, elim_gt_sum_product_formulas]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (sum_identity_tactic_sign_type fun σ : J → SubmoduleElimComp x w → F => ∑ θ, ∑ f, G (subalgebraIdentityIntermediateFieldSubmoduleRangeData m θ (fun q => σ q.1 q.2) f)).symm
lemma sum_identity_intermediate_field_submodule_range_data (G : (SubmoduleMatrixMatchingTransfer J T x w → F) → SubmoduleAddMonoidAlgebraFrame) : ∑ a, G a = ∑ Y, ∑ f, G (mvPolynomialMvPolynomialIntermediateFieldSubmoduleRangeData Y f) := by
  rw [sum_eq_elim]
  exact sum_identity_tactic_sign_type fun Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F => ∑ f, G (mvPolynomialMvPolynomialIntermediateFieldSubmoduleRangeData Y f)

lemma inl_eq_monomial (h1 : ElimCondition A) (z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F) : pImpl A IsOpenIsConnectedCondition z * prImpl (rangeInclusion etaleLam em e z) =
    adjoinEqTop ((fun q => z (.inr (.inr q))) = existsNumberFieldInlInr fun κ k => z (.inr (.inl (κ, k)))) *
    (submoduleInlInr (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (adjoinEqTop (RangeRenaming (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (fderivIdentityInl (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      polynomialRangeRenamingAddSubgroupCondition A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        prImpl fun k => z (.inr (.inl (κ, k))))) := by
  rw [pImpl, range_inclusion_eq_etale_lam, mul_assoc, mul_assoc, etale_lam_eq_range_renaming IsOpenIsConnectedCondition etaleLam em h1]

structure IntermediateFieldSubmoduleRangeData (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (m : J → IntermediateFieldMatrix x → F) (Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F) (f₁ f₂ : Bool × DualNumber J x → F) :
    Prop where
  vandermondeEqProd : RangeRenaming c
  ok : ∀ j, ActInrCondition (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (fderivIdentityInl c j)
  one : f₁ = filterIdentityInlInr c m
  two : f₂ = existsNumberFieldInlInr Y
  tr : ∃ σ, ∀ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c m σ κ (Y κ) * prImpl (Y κ) ≠ 0

lemma inl_gt_inr_intermediate_field_submodule_range_data (h1 : ElimCondition A) {z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F} (h : pImpl A IsOpenIsConnectedCondition z * prImpl (rangeInclusion etaleLam em e z) ≠ 0) :
    IntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [inl_eq_monomial IsOpenIsConnectedCondition etaleLam em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(prod_identity_indep c).1, fun j => (value_eq_zero_range_renaming_add_subgroup_condition h1 d j).1, fun j => funext fun k => congrFun ((prod_identity_indep c).2 j) (.inl k),
    prod_identity_indep b, prod_identity_indep a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩

lemma IntermediateFieldSubmoduleRangeData.two_fderiv_identity_eq (h4 : RangeRenamingElimConditionIntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition) {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {m : J → IntermediateFieldMatrix x → F} {Y Y' : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F}
    {f₁ f₂} (h : IntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition c m Y f₁ f₂) {σ} (h' : ∀ κ, CompValTheory.algebraicIndependentEqZero IsOpenIsConnectedCondition c m σ κ (Y' κ) * prImpl (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = existsNumberFieldInlInr Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (iff_range_renaming_matrix (L := Unit) (fderiv_identity_act_inr_condition c h.vandermondeEqProd) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)

lemma elim_eq_inl_intermediate_field_submodule_range_data (h1 : ElimCondition A) (h4 : RangeRenamingElimConditionIntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition) {z₀ : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F} (h : pImpl A IsOpenIsConnectedCondition z₀ * prImpl (rangeInclusion etaleLam em e z₀) ≠ 0)
    (z : CutOutInWeightElim J submoduleSubmonoidEnd x w → F) :
    ∑ a₁, ∑ a₂, adjoinEqTop ((fun q => Sum.elim (Sum.elim z a₁) a₂ (matrixAddSubgroupInlInr q)) = fun q => z₀ (matrixAddSubgroupInlInr q)) *
      (pImpl A IsOpenIsConnectedCondition (Sum.elim (Sum.elim z a₁) a₂) * prImpl (rangeInclusion etaleLam em e (Sum.elim (Sum.elim z a₁) a₂))) =
    adjoinEqTop ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      core A IsOpenIsConnectedCondition (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := inl_gt_inr_intermediate_field_submodule_range_data IsOpenIsConnectedCondition etaleLam em e h1 h
  have nm : ∀ m θ σ f₁ (Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (subalgebraIdentityIntermediateFieldSubmoduleRangeData m θ σ f₁)) (mvPolynomialMvPolynomialIntermediateFieldSubmoduleRangeData Y f₂) (matrixAddSubgroupInlInr q)) = fun q => z₀ (matrixAddSubgroupInlInr q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × IntermediateFieldMatrix x), Sum.forall (α := J × _), Sum.forall (α := IntermediateFieldFinInf x × _),
      Sum.forall (α := Bool × DualNumber J x), Prod.forall (α := J), Prod.forall (α := IntermediateFieldFinInf x), matrixAddSubgroupInlInr, subalgebraIdentityIntermediateFieldSubmoduleRangeData, mvPolynomialMvPolynomialIntermediateFieldSubmoduleRangeData, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sum_eq_subalgebra_identity, sum_identity_intermediate_field_submodule_range_data, nm]
  simp only [inl_eq_monomial IsOpenIsConnectedCondition etaleLam em e h1, Sum.elim_inl, Sum.elim_inr, subalgebraIdentityIntermediateFieldSubmoduleRangeData, mvPolynomialMvPolynomialIntermediateFieldSubmoduleRangeData, submoduleInlInr]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, value_eq_zero_equivalence_loc, zero_mul, sum_const_zero]
  simp only [hc, ← mul_identity_tactic_sign_type, mul_assoc, ← mul_sum, sum_identity_bool, one_identity_convex_hull_perimeters, one_mul, core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_identity_cond_false, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1 : (∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (fderivIdentityInl c j)) (θ (fderivIdentityInl c j))) ↔ ∀ j, θ j = θ (fderivIdentityInl c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => adjoinEqTop _), prod_identity, one_identity_equivalence_loc L.one, one_identity_equivalence_loc L.vandermondeEqProd, propext_exacts_eq e1]
  by_cases a : ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [value_eq_zero_convex_hull_perimeters a, zero_mul, mul_zero]
  by_cases n : ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c m (fun j k => σ (j, k)) κ (Y κ) * prImpl (Y κ) = 0
  · simp only [n, mul_zero]
  rw [one_identity_equivalence_loc (L.two_fderiv_identity_eq IsOpenIsConnectedCondition h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring

lemma elim_gt_intermediate_field_submodule_range_data (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : CutOutInWeightElimCondition A) (h3 : RangeRenamingCutOutInWeightCondition IsOpenIsConnectedCondition γ) (h4 : RangeRenamingElimConditionIntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition) (ν : MatrixCenterInvariant J submoduleSubmonoidEnd x → F)
    (h : Bool) : CutOutInWeightImpl (Sum.elim (fun _ => false) fun q : Bool × J × AddSubgroupInProof x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, mvPolynomialIteFalseRify x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : CutOutInWeightElim J submoduleSubmonoidEnd x w → F => ∑ a₁, ∑ a₂, adjoinEqTop ((fun q => Sum.elim (Sum.elim z a₁) a₂ (matrixAddSubgroupInlInr q)) = ν) *
        (pImpl A IsOpenIsConnectedCondition (Sum.elim (Sum.elim z a₁) a₂) * prImpl (rangeInclusion etaleLam em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n : ∃ z₀ : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F, (fun q => z₀ (matrixAddSubgroupInlInr q)) = ν ∧ pImpl A IsOpenIsConnectedCondition z₀ * prImpl (rangeInclusion etaleLam em e z₀) ≠ 0
  swap
  · refine CutOutInWeightImpl.aeval_iff.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, prod_identity_indep (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := inl_gt_inr_intermediate_field_submodule_range_data IsOpenIsConnectedCondition etaleLam em e h1 n
  have loc : CutOutInWeightImpl (Sum.elim (fun _ => false) fun q : Bool × J × AddSubgroupInProof x w => q.1 == h) 0 fun z : CutOutInWeightElim J submoduleSubmonoidEnd x w → F =>
      adjoinEqTop ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    CutOutInWeightImpl.det_log false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (cut_out_in_weight_eq_card h0 h2 h3 L.vandermondeEqProd L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (elim_eq_inl_intermediate_field_submodule_range_data IsOpenIsConnectedCondition etaleLam em e h1 h4 n)

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
