-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]

abbrev SubmoduleExistsNumberFieldMvPolynomial (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev SubmoduleMatchingTransfer (R : Type) := Bool ⊕ Bool × Option R
abbrev SubmoduleMatrixSubmoduleSubmoduleCondition (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev BtImpl (R : Type) (τ w : ℕ) := (Bool ⊕ SubmoduleMatrixSubmoduleSubmoduleCondition R τ) ⊕ Fin w
abbrev SubmoduleSlotsIdle (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev SubmoduleBtImpl (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × SubmoduleExistsNumberFieldMvPolynomial R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (SubmoduleExistsNumberFieldMvPolynomial R w ⊕ Bool × L → F) → SubmoduleAddMonoidAlgebraFrame)

def toLinearMapToAddMonoidHom (u : Bool × Fin 3 × Fin k → F) (b i) := normedFieldEqNorm fun j => u (b, i, j)
def cbImpl (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (adjoinEqTop (toLinearMapToAddMonoidHom u false 0 < e)) fun p => adjoinEqTop (cond p.2 (toLinearMapToAddMonoidHom u false 1 < toLinearMapToAddMonoidHom u p.1 2) (toLinearMapToAddMonoidHom u p.1 2 < toLinearMapToAddMonoidHom u false 1)))
def extendCond (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def evalEqUniv (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × SubmoduleExistsNumberFieldMvPolynomial R w → F)
    (g : Option (Bool × Bool) → F) : SubmoduleMatchingTransfer R → BtImpl R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (adjoinEqTop b)) (Sum.elim (adjoinEqTop <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (adjoinEqTop <| some p = ·) (extendCond e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def existsNumberFieldMvPolynomial (g g' : F) (m : SubmoduleExistsNumberFieldMvPolynomial R w → F) (x : Bool × L → F) : SubmoduleAddMonoidAlgebraFrame :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else adjoinEqTop (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def SubmoduleConditionSlotsIdle (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : SubmoduleMatchingTransfer R × BtImpl R τ w → F) (u : Bool × Fin 3 × Fin k → F)
    (m : Bool × SubmoduleExistsNumberFieldMvPolynomial R w → F) : Prop :=
  (∀ p, y p = evalEqUniv e₁ e₂ e₃ c u m (cbImpl e u) p.1 p.2) ∧ ComplIsComplStepRevData e (toLinearMapToAddMonoidHom u true) (toLinearMapToAddMonoidHom u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def existsIdealMvPolynomial (e : ℕ) (x : SubmoduleSlotsIdle τ L ⊕ SubmoduleMatchingTransfer R × BtImpl R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × SubmoduleExistsNumberFieldMvPolynomial R w → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (SubmoduleConditionSlotsIdle e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, existsNumberFieldMvPolynomial A (cbImpl e u (s, true)) (cbImpl e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def argDeduction (e : ℕ) (x : SubmoduleSlotsIdle τ L ⊕ SubmoduleMatchingTransfer R × BtImpl R τ w → F) : SubmoduleAddMonoidAlgebraFrame := ∑ u, ∑ v, ∑ m, existsIdealMvPolynomial e₁ e₂ e₃ A e x u v m

lemma submodule_gt_slots_idle {ι : Type} [Nonempty ι] (hA : ∀ b, HasSubmoduleBound s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → SubmoduleExistsNumberFieldMvPolynomial R w → F}
    {x : (ι → F) → Bool × L → F} (hg : CompCondition g) (hg' : CompCondition g') (hm : ∀ j, CompCondition (m · j)) (hx : ∀ j, CompCondition (x · j)) :
    HasSubmoduleBound (10 * s + 10 * (10 * s + 10 * (card (SubmoduleExistsNumberFieldMvPolynomial R w) + card L))) fun z => existsNumberFieldMvPolynomial A (g z) (g' z) (m z) (x z) := by
  have host : ∀ b, HasSubmoduleBound s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact submodule_identity_sum_fin_eq_sum_range_extend_injective hg (host _) (submodule_identity_sum_fin_eq_sum_range_extend_injective hg' (host _) (submodule_gt_host (submodule_gt_lie_subalgebra_lie_span hm fun _ => .const 0)
    (submodule_gt_lie_subalgebra_lie_span (fun i => hx (false, i)) fun i => hx (true, i))))

lemma card_in_proof_slots_idle {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    SubmoduleCard (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => cbImpl e fun p => x (r p) := by
  let _ := Val.aevalEqZeroSValid
  have lt : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, CompCondition (a · i)) → (∀ i, CompCondition (b · i)) →
      HasSubmoduleBound (5 * k + 1) fun x => adjoinEqTop (x o = adjoinEqTop (normedFieldEqNorm (a x) < normedFieldEqNorm (b x))) := fun o a b =>
    submodule_in_proof_const (submoduleSubmoduleGtSlotsIdle.submodule_gt_const k a b (.const 0) (.exists_arithmetic_abelian_heights o)) fun x => by simp [iff_a_identity]
  have lieSubalgebraLieSpan : ∀ b i j, CompCondition fun x : ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .exists_arithmetic_abelian_heights _
  refine submodule_in_proof_const (submodule_gt ?_) fun x => propext_exacts_eq funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [submodule_in_proof_const (lt (b := fun _ => valuationLeOne k e) _ (lieSubalgebraLieSpan false 0) fun _ => .const _) fun x => by rw [k_identity he]; rfl,
    lt _ (lieSubalgebraLieSpan s 2) (lieSubalgebraLieSpan false 1), lt _ (lieSubalgebraLieSpan false 1) (lieSubalgebraLieSpan s 2)]

lemma pow_identity_gt {ι : Type} (rc : Option (Bool × Fin τ) → ι) (powIdentitySlotsIdle : Bool × Fin 3 × Fin k → ι) (zModSlotsIdle : Bool × SubmoduleExistsNumberFieldMvPolynomial R w → ι)
    (coeffIffRange : Option (Bool × Bool) → ι) (o : ι) (p : SubmoduleMatchingTransfer R × BtImpl R τ w) : HasSubmoduleBound 128 fun x : ι → F => adjoinEqTop (x o =
      evalEqUniv e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (powIdentitySlotsIdle i)) (fun i => x (zModSlotsIdle i)) (fun i => x (coeffIffRange i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  have c0 : CompCondition fun _ : ι → F => (0 : F) := .const _
  have v : ∀ {f : _ → F}, CompCondition f → HasSubmoduleBound 128 fun x => adjoinEqTop (x o = f x) := fun h =>
    submodule_gt_sum_fin_eq_sum_range_extend_injective (.exists_arithmetic_abelian_heights o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.exists_arithmetic_abelian_heights _)
  · exact v (.const _)
  · exact v (.exists_arithmetic_abelian_heights _)
  · exact v (extend_gt e₂ (fun p => powIdentitySlotsIdle (b, p)) i)
  · exact v (.exists_arithmetic_abelian_heights _)
  · exact submodule_gt_sum_fin_eq_sum_range_extend_injective (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights _) (by cases t; exacts [.const _, .exists_arithmetic_abelian_heights _]) fun a b c e => a = (b + c) * e
  · exact v (.const _)
  · exact submodule_gt_sum_fin_eq_sum_range_extend_injective (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights _) (extend_gt e₁ (fun q => powIdentitySlotsIdle (false, cond q.1 1 0, q.2)) i)
      (extend_gt e₁ (fun q => powIdentitySlotsIdle (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [extend_gt e₃ (fun j => zModSlotsIdle (s, .inl j)) i, .exists_arithmetic_abelian_heights _])

lemma submodule_eq_pow_identity {ι : Type} {e : ℕ} (he : e < 2 ^ k) (powIdentitySlotsIdle : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame, HasSubmoduleBound (200 * k + 100) Φ ∧ ∀ x, x g = adjoinEqTop (toLinearMapToAddMonoidHom (fun i => x (powIdentitySlotsIdle i)) false 0 < e) →
      Φ x = adjoinEqTop (ComplIsComplStepRevData e (toLinearMapToAddMonoidHom (fun i => x (powIdentitySlotsIdle i)) true) (toLinearMapToAddMonoidHom (fun i => x (powIdentitySlotsIdle i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have c0 : CompCondition fun _ : ι → F => (0 : F) := .const _
  have lieSubalgebraLieSpan : ∀ b i j, CompCondition fun x : ι → F => x (powIdentitySlotsIdle (b, i, j)) := fun _ _ _ => .exists_arithmetic_abelian_heights _
  refine ⟨_, submodule_in_proof_arg_comp ((submodule_gt_lie_subalgebra_lie_span (lieSubalgebraLieSpan false 0) (lieSubalgebraLieSpan true 0)).mul (submodule_identity_sum_fin_eq_sum_range_extend_injective (.exists_arithmetic_abelian_heights g)
    (submodule_gt_host (submodule_gt_add k (lieSubalgebraLieSpan true 1) (fun _ => c0) (lieSubalgebraLieSpan false 1) (.const 1))
      (submodule_gt_add k (lieSubalgebraLieSpan false 2) (fun _ => c0) (lieSubalgebraLieSpan true 2) (.const 1)))
    (submodule_gt_host (submodule_gt_lie_subalgebra_lie_span (lieSubalgebraLieSpan false 0) fun i => .const (valuationLeOne k e i))
      (submodule_gt_host (submodule_gt_lie_subalgebra_lie_span (lieSubalgebraLieSpan false 1) fun _ => c0) (submodule_gt_lie_subalgebra_lie_span (lieSubalgebraLieSpan true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z : normedFieldEqNorm (fun _ : Fin k => (0 : F)) = 0 := by simp [Comp.sum_identity]
  rw [submodule_in_proof_sum_fin_eq_sum_range_extend_injective, mul_identity_tactic_sign_type, hx]
  refine propext_exacts_eq ?_
  simp only [← injective_in_proof.eq_iff, z, k_identity he, ComplIsComplStepRevData, toLinearMapToAddMonoidHom, p_iff, ZMod.val_one]
  omega

lemma submodule_card_slots_idle (hA : ∀ b, HasSubmoduleBound s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    HasSubmoduleBound (1000 * (s + card (SubmoduleMatchingTransfer R × BtImpl R τ w) + card (SubmoduleBtImpl R k w L) + 1)) (argDeduction e₁ e₂ e₃ A e) := by
  let ι := (SubmoduleSlotsIdle τ L ⊕ SubmoduleMatchingTransfer R × BtImpl R τ w) ⊕ SubmoduleBtImpl R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let powIdentitySlotsIdle : Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := submodule_eq_pow_identity he powIdentitySlotsIdle (.inr none)
  have slots := submodule_gt fun p => pow_identity_gt e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) powIdentitySlotsIdle
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := submodule_gt fun p : Fin 3 × Fin k => submodule_gt_arg_comp (ι := κ) (.exists_arithmetic_abelian_heights (.inl (.inl (.inl (.inl none)))))
    (.exists_arithmetic_abelian_heights (powIdentitySlotsIdle (true, p))) (.exists_arithmetic_abelian_heights (powIdentitySlotsIdle (false, p))) fun a b c => a ≠ 1 → b = c
  have filterFlatEvaluations := submodule_gt_prod fun s : Bool => submodule_gt_slots_idle A (ι := κ) hA (.exists_arithmetic_abelian_heights (.inr (some (s, true))))
    (.exists_arithmetic_abelian_heights (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .exists_arithmetic_abelian_heights _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .exists_arithmetic_abelian_heights _
  refine submodule_in_proof_arg_comp (submodule_in_proof_const (submodule_card ((card_in_proof_slots_idle he fun p => (.inr (.inl p) : ι)).use
    (((slots.mul h1).mul idle).mul filterFlatEvaluations))) fun x => ?_) (by simp; omega)
  simp only [inl_eq_sum, argDeduction, existsIdealMvPolynomial]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, powIdentitySlotsIdle, mul_identity_tactic_sign_type, SubmoduleConditionSlotsIdle, and_assoc, forall_comm (β := _ ≠ _)]

variable {D i : ℕ}
lemma add_le_pow_slots_idle (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    CoeffSupportCondition i (i + 1) (existsNumberFieldMvPolynomial A g g' m x) ∧ idealEqLog D (existsNumberFieldMvPolynomial A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold existsNumberFieldMvPolynomial
  split_ifs
  exacts [hA .., hA .., ⟨(SignTypeExactsCondition.adjoin_eq_top _).ep_impl, (one_bound_add_monoid_algebra_sign_type _).trans (one_le_pow₀ one_le_two)⟩]

lemma sum_le_card_slots_idle {B : Type} [Fintype B] {f : (B → F) → SubmoduleAddMonoidAlgebraFrame} {n : ℕ} (h : ∀ b, idealEqLog D (f b) ≤ 2 ^ n) :
    idealEqLog D (∑ b, f b) ≤ 2 ^ (card B + n) :=
  (sum_bound_sum_product_formulas _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
lemma prod_le_card_slots_idle {B : Type} [Fintype B] {f : B → SubmoduleAddMonoidAlgebraFrame} {n : ℕ} (h : ∀ b, idealEqLog D (f b) ≤ 2 ^ n) :
    idealEqLog D (∏ b, f b) ≤ 2 ^ (card B * n) :=
  (prod_bound _ _).trans ((prod_le_prod₀ (fun _ _ => value_nonneg _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
lemma mul_bound_in_proof_slots_idle {p : Prop} {a : SubmoduleAddMonoidAlgebraFrame} : idealEqLog D (adjoinEqTop p * a) ≤ idealEqLog D a :=
  mul_le_card.trans (mul_le_of_le_one_left (value_nonneg _ _) (one_bound_add_monoid_algebra_sign_type _))

lemma add_le_card_slots_idle (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    CoeffSupportCondition i (i + 1) (argDeduction e₁ e₂ e₃ A e x) ∧ idealEqLog D (argDeduction e₁ e₂ e₃ A e x) ≤ 2 ^ (card (SubmoduleBtImpl R k w L) + 4 * s) := by
  refine ⟨.mpr_in_proof fun _ _ => .mpr_in_proof fun _ _ => .mpr_in_proof fun _ _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul
    (.inl_mem_inr fun _ _ => (add_le_pow_slots_idle A hA ..).1), ?_⟩
  refine (sum_le_card_slots_idle fun _ => sum_le_card_slots_idle fun _ => sum_le_card_slots_idle fun _ =>
    mul_bound_in_proof_slots_idle.trans (prod_le_card_slots_idle fun _ => (add_le_pow_slots_idle A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
