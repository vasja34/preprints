-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.Matrix
public import TensorFoundation.TensorValuationMetrics.Cone

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset


variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : MeasureSubgroupEquivCondition S T) (h' : MeasureSubgroupEquivCondition T R) : MeasureSubgroupEquivCondition S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.intermediate_field_gt {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : MeasureSubgroupEquivCondition S T := by
  classical
  refine ⟨fun v x y => a v x * if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [hvImpl]), zero_mul]

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : MeasureSubgroupEquivCondition S T :=
  MeasureSubgroupEquivCondition.intermediate_field_gt (fun _ _ => 1) g (by simpa using h)

lemma MeasureSubgroupEquivCondition.refl_impl (S : (V → X) → K) : MeasureSubgroupEquivCondition S S := MeasureSubgroupEquivCondition.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.det_log {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : MeasureSubgroupEquivCondition S T :=
  MeasureSubgroupEquivCondition.intermediate_field_gt (fun v x => if v = o then a x else 1) g (by simpa using h)

def kroneckerMapEqTrace (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma MeasureSubgroupEquivCondition.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : MeasureSubgroupEquivCondition S T) (h' : MeasureSubgroupEquivCondition S' T') : MeasureSubgroupEquivCondition (kroneckerMapEqTrace S S') (kroneckerMapEqTrace T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1 * B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [kroneckerMapEqTrace, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

def comapIdentityProdConstOneEmpty (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma MeasureSubgroupEquivCondition.sum_gt_protected_sub (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    MeasureSubgroupEquivCondition (fun z : V → Y => ∑ t, a (z o) t * G t z) (comapIdentityProdConstOneEmpty o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have : IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra hNeInProof
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul hNeInProof) v (mem_univ v)
    by_cases hvImpl : v = o
    · subst hvImpl; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ hvImpl => by simp [hvImpl]) (by simp)]
    simp [comapIdentityProdConstOneEmpty]

lemma MeasureSubgroupEquivCondition.comap_identity_sub_is_closed_i_inter (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : MeasureSubgroupEquivCondition S (comapIdentityProdConstOneEmpty o G) := by
  rw [funext h]; exact MeasureSubgroupEquivCondition.sum_gt_protected_sub o a G

open Classical in
noncomputable def adjoinEqTop (p : Prop) : K := if p then 1 else 0
lemma indep_in_proof_tactic_sign_type (p : Prop) [Decidable p] : (adjoinEqTop p : K) = if p then 1 else 0 := by
  unfold adjoinEqTop; congr
@[simp] lemma one_identity_convex_hull_perimeters : (adjoinEqTop True : K) = 1 := by simp [adjoinEqTop]
@[simp] lemma value_eq_zero_equivalence_loc : (adjoinEqTop False : K) = 0 := by simp [adjoinEqTop]
lemma mul_identity_tactic_sign_type (p q : Prop) : (adjoinEqTop p * adjoinEqTop q : K) = adjoinEqTop (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma prod_identity (p : X → Prop) : (∏ i, adjoinEqTop (p i) : K) = adjoinEqTop (∀ i, p i) := by
  classical
  simp only [indep_in_proof_tactic_sign_type, prod_boole]; congr 1; simp
@[simp] lemma sum_eq_count_p (a : X) (f : X → K) : ∑ i, adjoinEqTop (a = i) * f i = f a := by
  classical simp [indep_in_proof_tactic_sign_type]
@[simp] lemma sum_identity_bool (a : X) (f : X → K) : ∑ i, adjoinEqTop (i = a) * f i = f a := by
  classical simp [indep_in_proof_tactic_sign_type]

structure DerivationConstLinOrdCases (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] DerivationConstLinOrdCases.fin
abbrev matrixSubIsClosedIInter (f : (V → X) → K) : DerivationConstLinOrdCases K V := ⟨X, f⟩
instance : Mul (DerivationConstLinOrdCases K V) := ⟨fun S T => matrixSubIsClosedIInter (kroneckerMapEqTrace S.f T.f)⟩
instance : One (DerivationConstLinOrdCases K V) := ⟨matrixSubIsClosedIInter fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => MeasureSubgroupEquivCondition (DerivationConstLinOrdCases.f S) (DerivationConstLinOrdCases.f T)

structure ProjectiveVarietiesConditionSubIsClosedIInter (ψ : DerivationConstLinOrdCases K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (matrixSubIsClosedIInter (F + G)) ≤ ψ (matrixSubIsClosedIInter F) + ψ (matrixSubIsClosedIInter G)
  zero : ∀ (X : Type) [Fintype X], ψ (matrixSubIsClosedIInter (0 : (V → X) → K)) = 0

variable {ψ φ : DerivationConstLinOrdCases K V → ℝ}

lemma ProjectiveVarietiesConditionSubIsClosedIInter.finrank_bound (h : ProjectiveVarietiesConditionSubIsClosedIInter ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : MeasureSubgroupEquivCondition S T) :
    ψ (matrixSubIsClosedIInter S) ≤ ψ (matrixSubIsClosedIInter T) := h.mono _ _ H
lemma ProjectiveVarietiesConditionSubIsClosedIInter.intermediate_field_gt (h : ProjectiveVarietiesConditionSubIsClosedIInter ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (matrixSubIsClosedIInter S) ≤ ψ (matrixSubIsClosedIInter T) := h.finrank_bound (MeasureSubgroupEquivCondition.sub' g H)

lemma ProjectiveVarietiesConditionSubIsClosedIInter.mpr_in_proof (h : ProjectiveVarietiesConditionSubIsClosedIInter ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (matrixSubIsClosedIInter (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (matrixSubIsClosedIInter (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]

lemma ProjectiveVarietiesConditionSubIsClosedIInter.infinite_place_le_log_height (h : ProjectiveVarietiesConditionSubIsClosedIInter ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (matrixSubIsClosedIInter (F i)) ≤ b) :
    ψ (matrixSubIsClosedIInter G) ≤ Fintype.card ι * b := by
  have : G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.mpr_in_proof _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma ProjectiveVarietiesConditionSubIsClosedIInter.value_nonneg_labelled_tensor (h : ProjectiveVarietiesConditionSubIsClosedIInter ψ) (T) : 0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (MeasureSubgroupEquivCondition.det_log default (fun _ => 0) (fun _ x => x) fun x => by simp)

open Classical in
lemma default_prod_mul_distrib_gt (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    MeasureSubgroupEquivCondition (fun x => if x = y then F y else 0) T := by
  refine MeasureSubgroupEquivCondition.intermediate_field_gt (fun v s => (if v = default then F y * (T t)⁻¹ else 1) * if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]

lemma ProjectiveVarietiesConditionSubIsClosedIInter.valuation_le_pow (h : ProjectiveVarietiesConditionSubIsClosedIInter ψ) (T : DerivationConstLinOrdCases K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  refine h.infinite_place_le_log_height (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert default_prod_mul_distrib_gt T.f y (1 : DerivationConstLinOrdCases K V).f (fun _ => ()) one_ne_zero

lemma cone_card : Cone (fun T : DerivationConstLinOrdCases K V => (Fintype.card (V → T.X) : ℝ)) {ψ | ProjectiveVarietiesConditionSubIsClosedIInter ψ} where
  closed := by
    have : {ψ : DerivationConstLinOrdCases K V → ℝ | ProjectiveVarietiesConditionSubIsClosedIInter ψ} = (⋂ (S) (T) (_ : S ≼ T), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S : DerivationConstLinOrdCases K V) (G), {ψ | ψ (matrixSubIsClosedIInter (S.f + G)) ≤ ψ S + ψ (matrixSubIsClosedIInter G)}) ∩
        ⋂ (S : DerivationConstLinOrdCases K V), {ψ | ψ (matrixSubIsClosedIInter (0 : (V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (matrixSubIsClosedIInter F) G, fun X _ => h.2 (matrixSubIsClosedIInter (0 : (V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((MeasureSubgroupEquivCondition.refl_impl _).mul h),
    fun X _ F G => by
      have : kroneckerMapEqTrace S.f (F + G) = kroneckerMapEqTrace S.f F + kroneckerMapEqTrace S.f G := funext fun z => by simp [kroneckerMapEqTrace, mul_add]
      show f (matrixSubIsClosedIInter (kroneckerMapEqTrace S.f (F + G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have : kroneckerMapEqTrace S.f (0 : (V → X) → K) = 0 := funext fun z => by simp [kroneckerMapEqTrace]
      show f (matrixSubIsClosedIInter (kroneckerMapEqTrace S.f (0 : (V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have : ∀ S T U, f (S * (T * U)) ≤ f (T * (S * U)) := fun S T U =>
      hf.mono _ _ (MeasureSubgroupEquivCondition.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (MeasureSubgroupEquivCondition.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (MeasureSubgroupEquivCondition.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  valuationLePow f hf U := ⟨hf.value_nonneg_labelled_tensor U, hf.valuation_le_pow U⟩

structure SubmoduleAddSubmonoid (φ : DerivationConstLinOrdCases K V → ℝ) : Prop extends ProjectiveVarietiesConditionSubIsClosedIInter φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem ProjectiveVarietiesConditionSubIsClosedIInter.aeval_identity_sub_is_closed_i_inter (h : ProjectiveVarietiesConditionSubIsClosedIInter ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × DerivationConstLinOrdCases K V × ℝ × DerivationConstLinOrdCases K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, SubmoduleAddSubmonoid φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨g, hg, g1, idealIdentity⟩ := (cone_card.aeval_eq_range R).fin_inf (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, idealIdentity⟩, fun r hr => by simpa [idealIdentity, g1] using hg.2 r hr 1⟩

lemma SubmoduleAddSubmonoid.mul' (h : SubmoduleAddSubmonoid φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (matrixSubIsClosedIInter (kroneckerMapEqTrace S T)) = φ (matrixSubIsClosedIInter S) * φ (matrixSubIsClosedIInter T) := h.mul (matrixSubIsClosedIInter S) (matrixSubIsClosedIInter T)

lemma SubmoduleAddSubmonoid.log_bound_is_closed_i_inter_prod_p_unit (h : SubmoduleAddSubmonoid φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (matrixSubIsClosedIInter T) := by
  rw [← h.one]
  exact h.mono _ _ (MeasureSubgroupEquivCondition.det_log default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)

lemma SubmoduleAddSubmonoid.log_height_le_finrank_sub_is_closed_i_inter (h : SubmoduleAddSubmonoid φ) (o : V) (a : X → K) : φ (matrixSubIsClosedIInter fun z : V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (MeasureSubgroupEquivCondition.det_log o a (fun _ _ => ()) fun x => (mul_one _).symm)

def finrankEqSubmodule (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma SubmoduleAddSubmonoid.pow (h : SubmoduleAddSubmonoid φ) (T : (V → X) → K) (n : ℕ) : φ (matrixSubIsClosedIInter (finrankEqSubmodule n T)) = φ (matrixSubIsClosedIInter T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.log_height_le_finrank_sub_is_closed_i_inter default fun _ => 1) (h.log_bound_is_closed_i_inter_prod_p_unit _ default (by simp [finrankEqSubmodule]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (MeasureSubgroupEquivCondition.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (MeasureSubgroupEquivCondition.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [finrankEqSubmodule, kroneckerMapEqTrace, Fin.prod_univ_succ, Fin.tail]

end MulUnusedSectionVarsTheory
