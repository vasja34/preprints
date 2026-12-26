-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.InlInr
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.LogNegMulLog

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem injective_gt_inl_lab {r r' : ρ} {i i' : κ} {ω ω' : UniformDyadicSample I j}
    (h : inlLab s I E j r i ω = inlLab s I E j r' i' ω') : r = r' ∧ i = i' ∧ ω = ω' := by
  have ho := congrFun h (.inl false)
  have ht := congrFun h (.inl true)
  simp only [inlLab, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at ho ht
  exact ⟨ht.1, ho.1, UniformDyadicSample.injective_cm_field_properties ho.2⟩

theorem inl_lab_identity (r : ρ) (i : κ) (ω : UniformDyadicSample I j) : tendstoGtElimDistinct s I E j (inlLab s I E j r i ω) = s.v r i := by
  rw [tendstoGtElimDistinct, sum_eq_single r, sum_eq_single i, sum_eq_single ω, ite_eq_left rfl]
  · exact fun ω' _ h => ite_eq_right fun e => h (injective_gt_inl_lab e).2.2.symm
  · simp
  · exact fun i' _ h => sum_eq_zero fun _ _ => ite_eq_right fun e => h (injective_gt_inl_lab e).2.1.symm
  · simp
  · exact fun r' _ h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun e => h (injective_gt_inl_lab e).1.symm
  · simp

theorem z_eq_inl_lab {z : MoveCarrier E → MoveCarrierLocal ρ κ I j} (h : tendstoGtElimDistinct s I E j z ≠ 0) :
    ∃ r i ω, z = inlLab s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨r, i, ω, by simpa using h3⟩

theorem ioc_eq_exp : Integral (tendstoGtElimDistinct s I E j) := fun z => by
  rcases eq_or_ne (tendstoGtElimDistinct s I E j z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, rfl, -⟩ := z_eq_inl_lab h
    exact ⟨s.v r i, inl_lab_identity r i ω⟩

def comapDistinct (r : ρ) (i : κ) : MoveCarrier E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

omit [Fintype ρ] [Fintype κ] in
theorem inl_lab_eq_comap_distinct (r : ρ) (i : κ) (ω : UniformDyadicSample I j) (v : MoveCarrier E) :
    (inlLab s I E j r i ω v).1 = comapDistinct r i v := by
  rcases v with (_ | _) | _ <;> rfl

def evalIdentityPostNode (s : FilteredColumnSystem BinaryIndex ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → UniformDyadicSample I j) (v : MoveCarrier E)
    (k : Fin n) : MoveCarrierLocal ρ κ I j :=
  inlLab s I E j (r k) (i k) (ω k) v

structure GroundNumberFieldConditionScalarColumnImage (s : FilteredColumnSystem BinaryIndex ρ κ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) : Prop where
  type : ∀ v, logLeFinrank (fun a => a) (fun k => comapDistinct (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem eval_identity_eq_comap_distinct (ω : Fin n → UniformDyadicSample I j) (v : MoveCarrier E) :
    logLeFinrank (fun a => a.1) (evalIdentityPostNode s E r i ω v) = logLeFinrank (fun a => a) fun k => comapDistinct (r k) (i k) v :=
  funext fun _ => card_equiv_equiv_eq fun k => by rw [evalIdentityPostNode, inl_lab_eq_comap_distinct]

theorem GroundNumberFieldConditionScalarColumnImage.eval_identity_eq_prod (h : GroundNumberFieldConditionScalarColumnImage s τ r i) (ω : Fin n → UniformDyadicSample I j) :
    moveCarrier s I E j n τ (evalIdentityPostNode s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) := by
  rw [moveCarrier, ite_eq_left_eq _ _ fun v => (eval_identity_eq_comap_distinct ω v).trans (h.type v)]
  exact prod_congr rfl fun k _ => inl_lab_identity (r k) (i k) (ω k)

theorem GroundNumberFieldConditionScalarColumnImage.eval_identity_ne_zero_scalar_column_image (h : GroundNumberFieldConditionScalarColumnImage s τ r i) (ω : Fin n → UniformDyadicSample I j) :
    moveCarrier s I E j n τ (evalIdentityPostNode s E r i ω) ≠ 0 := by
  rw [h.eval_identity_eq_prod]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem eval_identity_identity_scalar_column_image {z : MoveCarrier E → Fin n → MoveCarrierLocal ρ κ I j} (h : moveCarrier s I E j n τ z ≠ 0) :
    ∃ r i ω, GroundNumberFieldConditionScalarColumnImage s τ r i ∧ z = evalIdentityPostNode s E r i ω := by
  choose r i ω hz hvImpl using fun k =>
    z_eq_inl_lab (prod_ne_zero_iff.1 (value_ne_zero_matrix h) k (mem_univ k))
  obtain rfl : z = evalIdentityPostNode s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (eval_identity_eq_comap_distinct ω v).symm.trans (fin_prod_fin_equiv_eq h v), hvImpl⟩, rfl⟩

theorem exists_cm_field_properties (h : moveCarrier s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → UniformDyadicSample I j), GroundNumberFieldConditionScalarColumnImage s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := eval_identity_identity_scalar_column_image hz
  exact ⟨r, i, ω, ho⟩

theorem integral_in_proof_scalar_column_image : Integral (moveCarrier s I E j n τ) := fun z => by
  rcases eq_or_ne (moveCarrier s I E j n τ z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, ho, rfl⟩ := eval_identity_identity_scalar_column_image h
    exact ⟨∏ k, s.v (r k) (i k), by rw [ho.eval_identity_eq_prod, Int.cast_prod]⟩

omit [Fintype ρ] [Fintype κ] in
theorem GroundNumberFieldConditionScalarColumnImage.scalar_column_image (h : GroundNumberFieldConditionScalarColumnImage s τ r i) : logLeFinrank (fun a => a) i = inlInrCard τ := by
  funext c
  rw [inlInrCard, ← h.type]
  exact card_equiv_equiv_eq fun _ => Sum.inl_injective.eq_iff.symm

omit [Fintype ρ] [Fintype κ] in
theorem GroundNumberFieldConditionScalarColumnImage.row (h : GroundNumberFieldConditionScalarColumnImage s τ r i) : logLeFinrank (fun a => a) r = inlInrPadicTensorValuations τ := by
  funext c
  rw [inlInrPadicTensorValuations, ← h.type]
  exact card_equiv_equiv_eq fun _ => Sum.inr_injective.eq_iff.symm

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
