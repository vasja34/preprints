-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.OwnBoth
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

namespace CompUnusedVariablesTheorySubmoduleMembership
variable [Val] {J J' submoduleSubmonoidEnd P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def equivFinInlGt (j : J') : ℕ := Fintype.equivFin J' j

lemma equiv_fin_lt_card_inl_gt (j : J') : equivFinInlGt j < card J' := (Fintype.equivFin J' j).2
lemma i_eq_j_inl_gt {i j : J'} (h : equivFinInlGt i = equivFinInlGt j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma equiv_fin_eq_n {n : ℕ} (h : n < card J') : ∃ j : J', equivFinInlGt j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [equivFinInlGt]⟩

def elimCondSumProductFormulas (cd : ℕ → submoduleSubmonoidEnd → F) (S : J → Prop) (j : J) : Bool ⊕ submoduleSubmonoidEnd → F :=
  Sum.elim (fun b => cond b (adjoinEqTop (S j)) 0) (cd (finrankLeMinpoly S j))
def elimCondInlGt (cd : ℕ → submoduleSubmonoidEnd → F) (S : J → Prop) (j : J') : Bool ⊕ submoduleSubmonoidEnd → F :=
  Sum.elim (fun b => cond b (adjoinEqTop (equivFinInlGt j < dist_bound_power_estimates S)) 1) (cd (equivFinInlGt j))
def ElimCondInlCondition (cd : ℕ → submoduleSubmonoidEnd → F) (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) : Prop :=
  c = elimCondSumProductFormulas cd (fun j => c j (.inl true) = 1) ∧ c' = elimCondInlGt cd fun j => c j (.inl true) = 1
def ElimInlConditionInlGt (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) (v : J → Y) (v' : J' → Y) : Prop :=
  InlIdentityInlCondition (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → submoduleSubmonoidEnd → F} {S : J → Prop}

lemma inl_iff_elim_cond (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) :
    ElimCondInlCondition cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = elimCondSumProductFormulas cd S ∧ c' = elimCondInlGt cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [ElimCondInlCondition, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, elimCondSumProductFormulas cd S j (.inl true) = 1 ↔ S j := fun j => p_iff
    exact ⟨by rw [ElimCondInlCondition, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma iff_elim_cond_equiv_fin (hS : dist_bound_power_estimates S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : ElimInlConditionInlGt (elimCondSumProductFormulas cd S) (elimCondInlGt cd S) v v' ↔ ∀ j j', S j → finrankLeMinpoly S j = equivFinInlGt j' → v j = v' j' := by
  have lt : ∀ j, S j → finrankLeMinpoly S j < card J' := fun j h => (card_lt_card_equiv_fin_lt h).trans_le hS
  simp only [ElimInlConditionInlGt, InlIdentityInlCondition, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, elimCondSumProductFormulas, elimCondInlGt, cond, p_iff]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ card_lt_card_equiv_fin_lt a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := equiv_fin_eq_n (lt j a)
      refine .inr ⟨j', e ▸ card_lt_card_equiv_fin_lt a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (i_eq_j b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (i_eq_j_inl_gt ((hcd _ (lt j a) _ (equiv_fin_lt_card_inl_gt i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := n_identity_arg_comp a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (i_eq_j b' b ((hcd _ (equiv_fin_lt_card_inl_gt j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (i_eq_j_inl_gt (hcd _ (equiv_fin_lt_card_inl_gt j') _ (equiv_fin_lt_card_inl_gt i) t).symm))

lemma equiv_fin_identity_inl_gt [Fintype Y] [Zero Y] (hS : dist_bound_power_estimates S ≤ card J') (p : J → Y) (V : Y → SubmoduleAddMonoidAlgebraFrame) :
    ∑ y : J' → Y, adjoinEqTop (∀ j j', S j → finrankLeMinpoly S j = equivFinInlGt j' → p j = y j') *
      ∏ j', (if equivFinInlGt j' < dist_bound_power_estimates S then V (y j') else adjoinEqTop (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, adjoinEqTop (∀ j, S j → finrankLeMinpoly S j = equivFinInlGt j' → p j = v) *
      (if equivFinInlGt j' < dist_bound_power_estimates S then V v else adjoinEqTop (v = 0)) =
      (canonicalHeightsPowerEstimates S (equivFinInlGt j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : canonicalHeightsPowerEstimates S (equivFinInlGt j') with _ | j
    · have h := canonical_heights_iff_dist_bound.1 e
      have : ∀ v, ∀ j, S j → finrankLeMinpoly S j = equivFinInlGt j' → p j = v := fun v j a b => absurd (card_lt_card_equiv_fin_lt a) (b ▸ h.not_gt)
      simpa [one_identity_equivalence_loc (this _), h.not_gt] using sum_identity_bool (K := SubmoduleAddMonoidAlgebraFrame) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := canonical_heights_iff.1 e
      have : ∀ v, (∀ i, S i → finrankLeMinpoly S i = equivFinInlGt j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [i_eq_j a' a (b'.trans b.symm)]⟩
      have l : equivFinInlGt j' < dist_bound_power_estimates S := b ▸ card_lt_card_equiv_fin_lt a
      simp [this, l, a]
  rw [← elim_eq_prod_power_estimates (fun j' : J' => canonicalHeightsPowerEstimates S (equivFinInlGt j')) _ fun j h => ?_]
  · simp only [← one, ← sum_identity_cond_false]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prod_identity, propext_exacts_eq forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := equiv_fin_eq_n ((card_lt_card_equiv_fin_lt a).trans_le hS)
    exact ⟨j', canonical_heights_iff.2 ⟨a, e.symm⟩, fun i q => i_eq_j_inl_gt ((canonical_heights_iff.1 q).2.symm.trans e.symm)⟩

def submoduleRecInl (recInl : (P ⊕ W₀ → F) → SubmoduleAddMonoidAlgebraFrame) (a : F) (p : P → F) (w : W₀ → F) : SubmoduleAddMonoidAlgebraFrame :=
  if a = 1 then adjoinEqTop (w = 0) else recInl (Sum.elim p w)
def submoduleInlGt (recInl : (P ⊕ W₀ → F) → SubmoduleAddMonoidAlgebraFrame) (a : F) (p : P → F) (w : W₀ → F) : SubmoduleAddMonoidAlgebraFrame :=
  if a = 1 then recInl (Sum.elim p w) else adjoinEqTop (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype submoduleSubmonoidEnd]

lemma submodule_eq_elim_sum_product_formulas (recInl : (P ⊕ W₀ → F) → SubmoduleAddMonoidAlgebraFrame) {E : (W₀ → F) → SubmoduleAddMonoidAlgebraFrame} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, submoduleRecInl recInl (adjoinEqTop s) p w * E w = if s then 1 else ∑ w, recInl (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [submoduleRecInl, a, h]
lemma submodule_eq_elim_inl_gt (recInl : (P ⊕ W₀ → F) → SubmoduleAddMonoidAlgebraFrame) {E : (W₀ → F) → SubmoduleAddMonoidAlgebraFrame} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, submoduleInlGt recInl (adjoinEqTop s) p w * E w = if s then ∑ w, recInl (Sum.elim p w) * E w else adjoinEqTop (p = 0) := by
  by_cases a : s
  · simp [submoduleInlGt, a]
  · by_cases b : p = 0 <;> simp [submoduleInlGt, a, b, h]

def inlGt (cd : ℕ → submoduleSubmonoidEnd → F) (R₀ : (P ⊕ W₀ → F) → SubmoduleAddMonoidAlgebraFrame) (R₁ : (P ⊕ W₁ → F) → SubmoduleAddMonoidAlgebraFrame) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (ElimCondInlCondition cd c c') * ((∏ j, adjoinEqTop (c j (.inl true) = 1 ↔ S j) * submoduleRecInl R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', submoduleInlGt R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem inl_gt_eq_elim (hS : dist_bound_power_estimates S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → SubmoduleAddMonoidAlgebraFrame) (R₁ : (P ⊕ W₁ → F) → SubmoduleAddMonoidAlgebraFrame) {E₀ : (W₀ → F) → SubmoduleAddMonoidAlgebraFrame} {E₁ : (W₁ → F) → SubmoduleAddMonoidAlgebraFrame} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {elimExtend : (P → F) → Y} (hp : elimExtend.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ submoduleSubmonoidEnd → F, ∑ y, ∑ w, ∑ w', inlGt cd R₀ R₁ S p c c' y w w' *
      (adjoinEqTop (ElimInlConditionInlGt c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) y w w', inlGt cd R₀ R₁ S p c c' y w w' *
      (adjoinEqTop (ElimInlConditionInlGt c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      adjoinEqTop (c = elimCondSumProductFormulas cd S) * (adjoinEqTop (c' = elimCondInlGt cd S) * (adjoinEqTop (ElimInlConditionInlGt c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j)) *
        ((∏ j, submoduleRecInl R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, submoduleInlGt R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (adjoinEqTop (c = _)), mul_identity_tactic_sign_type, ← propext_exacts_eq (inl_iff_elim_cond c c'), ← mul_identity_tactic_sign_type]
    simp only [inlGt, prod_mul_distrib, prod_identity]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sum_identity_bool]
  rw [sum_identity_cond_false fun j w => submoduleRecInl R₀ (elimCondSumProductFormulas cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => sum_identity_cond_false fun j w => submoduleInlGt R₁ (elimCondInlGt cd S j (.inl true)) (y j) w * E₁ w]
  simp only [iff_elim_cond_equiv_fin hS hcd, hp.eq_iff, elimCondSumProductFormulas, elimCondInlGt, Sum.elim_inl, cond, submodule_eq_elim_sum_product_formulas _ h₀, submodule_eq_elim_inl_gt _ h₁,
    mul_left_comm (adjoinEqTop _), ← mul_sum]
  rw [equiv_fin_identity_inl_gt hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end CompUnusedVariablesTheorySubmoduleMembership
end
end ArithmeticProofFramework.DyadicCycleBound
