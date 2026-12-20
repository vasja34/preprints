-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.ActInrCondition
public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.ToRingHomEqFinrank

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : AddMonoidAlgebraData} {J submoduleSubmonoidEnd : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] (A : MatrixAddSubgroup x w)

def AddSubgroupElimCondition (D i : ℕ) (p : AddMonoidAlgebraData) : Prop := ∀ (y : Bool → AddSubgroupInProof x w → F) t,
  ConstVarSaturationData D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, adjoinEqTop (InlConditionElimComp a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev maximalIdealMembership (b : Bool) : MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w := .inl (.inl (.inl (.inl b)))
def hcoordEach (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (y : J → AddSubgroupInProof x w → F) (t : J → Bool × AddSubgroupInProof x w → F) (v : J → MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (RangeRenaming c) * (adjoinEqTop (∀ j, v j = v (fderivIdentityInl c j)) *
    ∏ j, existsMatrixTrace A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_eq_elim_comap_eq_valuation {R : Type} {a : Bool ⊕ R → F} (h : hvImpl a ≤ 1) (k : Bool → ℕ) :
    ∑ st : ThreeSymbols, adjoinEqTop ((fun c => if st = some c then 1 else 0) = k) * adjoinEqTop (InlConditionElimComp a st) =
      (adjoinEqTop ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : SubmoduleAddMonoidAlgebraFrame) := by
  obtain ⟨s, hs⟩ : ∃ s : ThreeSymbols, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [hvImpl, sum_identity_to_ring_hom_eq_finrank, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, InlConditionElimComp a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← propext_exacts_eq (hs c), a_identity_arg_comp]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, p_iff]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (adjoinEqTop (_ = s)), sum_identity_bool]

lemma elim_identity_hcoord_each (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : AddSubgroupElimCondition A D i p) (y y' : AddSubgroupInProof x w → F) (t t' : Bool × AddSubgroupInProof x w → F) :
    FilterExpConditionFibreNofun D i p 1 0 (fun _ : Unit => adjoinEqTop (y = y') * submoduleActInrCondition t * submoduleActInrCondition t')
      (fun _ (v : MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * submoduleActInrCondition t'))
      fun _ v c => if v (maximalIdealMembership c) = 1 then 1 else 0 := by
  refine (add_gt_mul_to_ring_hom_eq_finrank (m' := 0) (FilterExpConditionFibreNofun.ack_membership fun _ : Unit => h2 (cond · y' y) t) (fun _ => submoduleActInrCondition t') (fun _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl)
    fun _ => by simpa [submoduleActInrCondition] using one_bound_add_monoid_algebra_sign_type _).congr (fun _ => by simp only [submoduleActInrCondition, ← mul_identity_tactic_sign_type, cond]; ring) fun _ k => ?_
  simp only [sum_eq_elim, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset ThreeSymbols))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (sum_eq_elim_comap_eq_valuation (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma inl_identity_hcoord_each (t : Bool × AddSubgroupInProof x w → F) : FilterExpConditionFibreNofun D i p 1 0 (fun _ : Unit => submoduleActInrCondition t)
    (fun _ (v : MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F) => adjoinEqTop ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * submoduleActInrCondition t)
    fun _ v c => if v (maximalIdealMembership c) = 1 then 1 else 0 := by
  refine ((FilterExpConditionFibreNofun.const (f := fun _ : Unit => submoduleActInrCondition t) (m := 0) (fun _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl)
    fun _ => by simpa [submoduleActInrCondition] using one_bound_add_monoid_algebra_sign_type _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (adjoinEqTop (_ = (0 : MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F))), sum_identity_bool]
  simp

lemma submodule_identity_hcoord_each (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : AddSubgroupElimCondition A D i p) (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (y : J → AddSubgroupInProof x w → F)
    (t : J → Bool × AddSubgroupInProof x w → F) :
    FilterExpConditionFibreNofun D i p (card J) 0 (fun _ : Unit => adjoinEqTop (RangeRenaming c ∧ ∀ i j, InlInrCondition c i j → ∀ k, y i k = y j k) * ∏ j, submoduleActInrCondition (t j))
      (fun _ => hcoordEach A c y t) fun _ v b => wt fun j => v j (maximalIdealMembership b) * c j (.inl false) := by
  by_cases hvImpl : RangeRenaming c
  swap
  · exact const_aeval_iff (fun _ => by simp [hvImpl]) fun _ _ => by simp [hcoordEach, hvImpl]
  have h := fderiv_identity_act_inr_condition c hvImpl
  let f := fun j (v : MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F) => existsMatrixTrace A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => adjoinEqTop (c j (.inl true) = 1 → ∀ k, y j k = y (fderivIdentityInl c j) k) * submoduleActInrCondition (t j)
  have one : ∀ j : {j // InlCondition c j}, FilterExpConditionFibreNofun D i p 1 0 (fun _ : Unit => g j * if fderivIdentityInl c j = j then 1 else g (fderivIdentityInl c j))
      (fun _ v => f j v * if fderivIdentityInl c j = j then 1 else f (fderivIdentityInl c j) v)
      fun _ v b => if v (maximalIdealMembership b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : fderivIdentityInl c j = j
    · simpa only [f, g, existsMatrixTrace, n, inl_ne_one h n, ite_true, ite_false, mul_one, false_imp_iff, one_identity_convex_hull_perimeters, one_mul]
        using inl_identity_hcoord_each (t j)
    · have k := inl_identity_act_inr_condition h n a
      refine (elim_identity_hcoord_each h0 h1 h2 (y j) (y (fderivIdentityInl c j)) (t j) (t (fderivIdentityInl c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (fderivIdentityInl c j) <;> simp [e]
      · simp only [f, existsMatrixTrace, n, k, ite_true, ite_false]
  refine sum_congr_exacts (n := fun _ v b => ∑ j : {j // InlCondition c j}, if v j (maximalIdealMembership b) = 1 then 1 else 0)
    (((FilterExpConditionFibreNofun.inl_mem_inr one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [propext_exacts_eq (and_iff_right hvImpl), iff_inl h, ← prod_identity, ← prod_mul_distrib, prod_pair (inl_condition_iff h)]
  · simp only [hcoordEach, hvImpl, one_identity_convex_hull_perimeters, one_mul]
    exact prod_identity_to_ring_hom_eq_finrank (inl_condition_iff h) (fun v : {j // InlCondition c j} → MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F =>
      adjoinEqTop ((fun b => ∑ j, if v j (maximalIdealMembership b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (value_eq_zero_range h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (InlCondition c)) (by simp) fun j => if v j (maximalIdealMembership b) = 1 then 1 else 0, sum_filter,
      sum_identity_to_ring_hom_eq_finrank]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (maximalIdealMembership b) = 1
    · have := not_not.1 fun o => cast_eq_one.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, InlCondition, this]
    · simp [cast_eq_one.1 a]

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
