-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.AddMonoidAlgebraFrame
public import TensorFoundation.TensorValuationMetrics.Unfold
public import TensorFoundation.TensorValuationMetrics.ValuationLeOne

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def adjoinEqTop (p : Prop) : K := if p then 1 else 0
lemma indep_in_proof_tactic_sign_type (p : Prop) [Decidable p] : (adjoinEqTop p : K) = if p then 1 else 0 := by
  unfold adjoinEqTop; congr
@[simp] lemma one_identity_convex_hull_perimeters : (adjoinEqTop True : K) = 1 := by simp [adjoinEqTop]
@[simp] lemma value_eq_zero_equivalence_loc : (adjoinEqTop False : K) = 0 := by simp [adjoinEqTop]
lemma mul_identity_tactic_sign_type (p q : Prop) : (adjoinEqTop p * adjoinEqTop q : K) = adjoinEqTop (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma value_eq_zero_convex_hull_perimeters {p : Prop} (h : ¬ p) : (adjoinEqTop p : K) = 0 := by simp [h]
lemma one_identity_equivalence_loc {p : Prop} (h : p) : (adjoinEqTop p : K) = 1 := by simp [h]
lemma propext_exacts_eq {p q : Prop} (h : p ↔ q) : (adjoinEqTop p : K) = adjoinEqTop q := by rw [propext h]
lemma prod_identity_indep {p : Prop} (h : (adjoinEqTop p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma prod_identity (p : X → Prop) : (∏ i, adjoinEqTop (p i) : K) = adjoinEqTop (∀ i, p i) := by
  simp only [indep_in_proof_tactic_sign_type, prod_boole]; congr 1; simp
@[simp] lemma sum_eq_count_p (a : X) (f : X → K) : ∑ i, adjoinEqTop (a = i) * f i = f a := by simp [indep_in_proof_tactic_sign_type]
@[simp] lemma sum_identity_bool (a : X) (f : X → K) : ∑ i, adjoinEqTop (i = a) * f i = f a := by simp [indep_in_proof_tactic_sign_type]
lemma sum_identity_unit [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (adjoinEqTop (Q a) : K) = adjoinEqTop p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sum_identity_cond_false {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma prod_eq_sum_tactic_sign_type {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma inl_eq_sum {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma range_identity_tactic_sign_type {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, adjoinEqTop (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra hNeInProof
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (prod_identity_indep (left_ne_zero_of_mul hNeInProof) y hy).symm
  · rw [propext_exacts_eq (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma sum_equiv_equiv_gt {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sum_identity_tactic_sign_type {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def SignTypeExactsCondition (w : K) : Prop := ∃ s : SignType, w = s
lemma SignTypeExactsCondition.adjoin_eq_top (p : Prop) : SignTypeExactsCondition (adjoinEqTop p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma SignTypeExactsCondition.ack_membership : SignTypeExactsCondition (1 : K) := ⟨1, by simp⟩
lemma SignTypeExactsCondition.aeval_iff : SignTypeExactsCondition (0 : K) := ⟨0, by simp⟩
lemma SignTypeExactsCondition.sign_type_prod_induction : SignTypeExactsCondition (-1 : K) := ⟨-1, by simp⟩
lemma SignTypeExactsCondition.coe (s : SignType) : SignTypeExactsCondition (s : K) := ⟨s, rfl⟩
lemma SignTypeExactsCondition.mul {a b : K} (h : SignTypeExactsCondition a) (h' : SignTypeExactsCondition b) : SignTypeExactsCondition (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma SignTypeExactsCondition.inl_mem_inr {f : X → K} (h : ∀ i, SignTypeExactsCondition (f i)) : SignTypeExactsCondition (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => SignTypeExactsCondition.mul) SignTypeExactsCondition.ack_membership fun i _ => h i
lemma SignTypeExactsCondition.computable_gt_is_saturated {p : Prop} {_ : Decidable p} {a b : K} (h : SignTypeExactsCondition a) (h' : SignTypeExactsCondition b) : SignTypeExactsCondition (if p then a else b) := by
  split_ifs <;> assumption
macro "submoduleArgComp" : tactic => `(tactic| (intros; repeat' first
  | exact SignTypeExactsCondition.adjoin_eq_top _ | exact SignTypeExactsCondition.ack_membership | exact SignTypeExactsCondition.aeval_iff | exact SignTypeExactsCondition.sign_type_prod_induction | exact SignTypeExactsCondition.coe _ | assumption
  | apply SignTypeExactsCondition.computable_gt_is_saturated | apply SignTypeExactsCondition.mul))
end
end ArithmeticProofFramework.DyadicCycleBound
