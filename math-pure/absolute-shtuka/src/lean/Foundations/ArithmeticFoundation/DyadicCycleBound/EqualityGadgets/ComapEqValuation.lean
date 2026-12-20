-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ElimComp
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ValLeftNeZeroOfMul

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixAddSubgroup
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma p_iff_comap_eq_valuation {p : Prop} : (adjoinEqTop p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma iff_r {p : Prop} : (adjoinEqTop p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def elimComapEqValuation (t : ThreeSymbols) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => adjoinEqTop (t = some c)) fun r => adjoinEqTop (∃ j, e j = r)

lemma elim_iff_comap_eq_valuation {t t' : ThreeSymbols} {e : J → R} : InlConditionElimComp (elimComapEqValuation t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k : ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← p_iff_comap_eq_valuation (p := t = some c), ← p_iff_comap_eq_valuation (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
lemma t_identity_comap_eq_valuation {J' : Type} {t t' : ThreeSymbols} {e : J → R} {e' : J' → R} (h : elimComapEqValuation t e = elimComapEqValuation t' e') : t = t' :=
  (elim_iff_comap_eq_valuation (e := e)).1 (by rw [h]; exact elim_iff_comap_eq_valuation.2 rfl)
lemma elim_eq_zero_comap_eq_valuation (e : J → R) : hvImpl (elimComapEqValuation none e) = 0 := by simp [hvImpl, wt, elimComapEqValuation]
lemma elim_eq_one (b : Bool) (e : J → R) : hvImpl (elimComapEqValuation (some b) e) = 1 := by
  simp [hvImpl, wt, elimComapEqValuation, p_iff_comap_eq_valuation, filter_eq]
lemma elim_identity_comap_eq_valuation [Fintype R] [Fintype J] (t : ThreeSymbols) {e : J → R} (he : e.Injective) :
    wt (elimComapEqValuation t e) = hvImpl (elimComapEqValuation t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [hvImpl, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [elimComapEqValuation, Sum.elim_inr, p_iff_comap_eq_valuation]

def IsLeftCondition (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma subgroup_gt_comap_eq_valuation [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, CompCondition (a · k))
    (hθ : ∀ k, CompCondition (θ · k)) : SubgroupValLeftNeZeroOfMul D i ((2 + card R) * w) fun z => adjoinEqTop (IsLeftCondition (a z) (θ z)) :=
  .fderiv_bound ((submodule_gt fun q => submodule_gt_arg_comp (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def inrComapEqValuation (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma elim_eq_sum [Fintype R] [Fintype J] (t : ThreeSymbols) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ θ, adjoinEqTop (IsLeftCondition (elimComapEqValuation t e) θ) * H (inrComapEqValuation e θ) = ∑ z, H z := by
  rw [← range_identity_tactic_sign_type 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (propext_exacts_eq (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [elimComapEqValuation, iff_r]

def comapEqValuation [Fintype M] (maskSubmodule : M → K → F) (a : K → F) (B : M → SubmoduleAddMonoidAlgebraFrame) : SubmoduleAddMonoidAlgebraFrame := ∑ m, adjoinEqTop (a = maskSubmodule m) * B m

section
variable [Fintype M] {maskSubmodule : M → K → F} {a : K → F} {B : M → SubmoduleAddMonoidAlgebraFrame}
lemma mask_submodule_identity (h : maskSubmodule.Injective) (m : M) : comapEqValuation maskSubmodule (maskSubmodule m) B = B m := by
  simp only [comapEqValuation, h.eq_iff, sum_eq_count_p]
lemma a_eq_mask_submodule (h : comapEqValuation maskSubmodule a B ≠ 0) : ∃ m, a = maskSubmodule m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => prod_identity_indep (left_ne_zero_of_mul k.2)
lemma subgroup_gt_mask_submodule [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → SubmoduleAddMonoidAlgebraFrame} (ha : ∀ k, CompCondition (a · k))
    (h : ∀ m, SubgroupValLeftNeZeroOfMul D i s (B · m)) :
    SubgroupValLeftNeZeroOfMul D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => comapEqValuation maskSubmodule (a z) (B z) :=
  .x_gt_from_cols fun m => (SubgroupValLeftNeZeroOfMul.fderiv_bound ((submodule_gt fun k => submodule_gt_arg_comp (ha k) (ha k) (ha k) fun u _ _ => u = maskSubmodule m k).mono (by simp)
    fun _ => propext_exacts_eq funext_iff.symm)).mul (h m)
lemma sum_eq_mask_submodule [Fintype K] (h : maskSubmodule.Injective) {f : (K → F) → SubmoduleAddMonoidAlgebraFrame} (hf : ∀ a, f a ≠ 0 → ∃ m, a = maskSubmodule m) :
    ∑ a, f a = ∑ m, f (maskSubmodule m) :=
  (Fintype.sum_of_injective maskSubmodule h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma sum_eq_elim_comap_eq_valuation {n : ℕ} (t : ThreeSymbols) (f : Fin n → SubmoduleAddMonoidAlgebraFrame) (g : Bool → SubmoduleAddMonoidAlgebraFrame) :
    ∑ c, adjoinEqTop (none = t) * f c + ∑ b, adjoinEqTop (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cut_out_in_weight_gt_sum [Fintype A] {T : (A → F) → (Λ → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ u, CutOutInWeightImpl sd b (T u)) :
    CutOutInWeightImpl sd (b + card A) fun x => ∑ u, T u x := CutOutInWeightImpl.algebra_map_iff (by simp) h
lemma cut_out_in_weight_gt_bool (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → SubmoduleAddMonoidAlgebraFrame) :
    CutOutInWeightImpl sd 0 fun x => T fun a => x (r a) := .det_log p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma cut_out_in_weight_gt_equality_gadgets {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → SubmoduleAddMonoidAlgebraFrame) : CutOutInWeightImpl sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .det_log p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma cut_out_in_weight_gt_r {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (rComapEqValuation : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → SubmoduleAddMonoidAlgebraFrame) :
    CutOutInWeightImpl sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .det_log p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (rComapEqValuation a))
lemma cut_out_in_weight_gt_comap_eq_valuation [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → SubmoduleAddMonoidAlgebraFrame}
    (h : ∀ u, CutOutInWeightImpl sd 0 (T u)) : CutOutInWeightImpl sd (card A) fun x => T (fun a => x (r a)) x :=
  ((cut_out_in_weight_gt_sum fun u => (cut_out_in_weight_gt_bool r p hr fun v => adjoinEqTop (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sum_identity_bool _ (T · x)).symm
end

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixAddSubgroup
