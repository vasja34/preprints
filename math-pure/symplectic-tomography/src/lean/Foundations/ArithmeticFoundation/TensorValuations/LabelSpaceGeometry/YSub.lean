-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ExpBound
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ComapComapSubmoduleInlToRightData

@[expose] public section

open Finset

namespace ArithmeticProofFramework.SubIntegralTheory
open SpaceAnalyticAtCondition

theorem sum_identity_y_sub {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]

structure IndepCondition (P Z Ω : Type) [Fintype Ω] where
  O : MemConstMaxMaxData
  F : TensorValuation P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.DistLeAdd O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace IndepCondition
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : IndepCondition P Z Ω)
  {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (labelledTensor B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else Real.exp (eNNRealLeBall D.F D.w D.σ (labelledTensor T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem value_pos_label_space_geometry : 0 < D.G := by linarith [D.F.value_nonneg_label_space_geometry (id : P → P), show D.G = D.F.g (id : P → P) + 1 from rfl]

omit [Fintype Z] [DecidableEq Z] in
theorem value_pos_y_sub (B : (∀ p, X p) → ℚ) : 0 < D.φ B := Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem mul_identity_y_sub {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (tensorKroneckerProduct B B') = D.φ B * D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl

theorem valuation_le_gam : D.u (0 : (∀ v, Y v) → ℚ) = 0 := by simp [u]

theorem exp_identity_y_sub {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) : D.u T = Real.exp (eNNRealLeBall D.F D.w D.σ (labelledTensor T id) / D.G) := by
  simp [u, h]

theorem value_nonneg_y_sub (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem eq_or_ne_trans_le_le {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : IsRationalTensorRestriction S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.valuation_le_gam.trans_le (D.value_nonneg_y_sub T)
  rw [D.exp_identity_y_sub hS, D.exp_identity_y_sub (h.lam_ne_zero hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (TensorValuation.finrank_bound _ h id) (D.nonneg ω)) D.value_pos_label_space_geometry.le

theorem mul_identity_tensor_kronecker_product (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (tensorKroneckerProduct S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show tensorKroneckerProduct (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, valuation_le_gam, valuation_le_gam, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show tensorKroneckerProduct S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, valuation_le_gam, valuation_le_gam, mul_zero]
  rw [D.exp_identity_y_sub (value_ne_zero_of_isomorphic hS hT), D.exp_identity_y_sub hS, D.exp_identity_y_sub hT, polynomial_identity_label_space_geometry _ _ hS hT, add_div, Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem polynomial_identity_y_sub (x : LabelledTensor P) : eNNRealLeBall D.F D.w D.σ (labelledTensor x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl

theorem push_identity_y_sub {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.exp_identity_y_sub (push_ne_zero h _), polynomial_identity_comap_comap_submodule_inl_to_right_data D.F D.σ (labelledTensor B Sum.inl), φ, ← D.polynomial_identity_y_sub (labelledTensor B id)]
  rfl

def IntegralCondition (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem IntegralCondition.self (h : Integral T) : D.IntegralCondition T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem IntegralCondition.mono (h : D.IntegralCondition T r) (hr : r ≤ r') : D.IntegralCondition T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩

theorem IntegralCondition.value_nonneg_labelled_tensor (h : D.IntegralCondition T r) : 0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.value_nonneg_y_sub _).trans hu

theorem IntegralCondition.valuation_le_mul (h : D.IntegralCondition T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩

theorem IntegralCondition.add (h : D.IntegralCondition T r) (h' : D.IntegralCondition T' r') : D.IntegralCondition (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'

theorem IntegralCondition.finrank_bound_protected_padic_val_rat (h : D.IntegralCondition T r) (hW : MaxCondition W T) : D.IntegralCondition W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres : ∀ j, MaxCondition (applyTensorMaps (fun v a b => (C v a b : ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (sum_identity_hres ..), fun j => (hres j).valuation_le_mul (hS j),
    (sum_le_sum fun j _ => D.eq_or_ne_trans_le_le (hres j).finrank_bound).trans hu⟩

protected theorem IntegralCondition.kronecker_map_eq_trace (h : D.IntegralCondition T r) (hW : Integral W) : D.IntegralCondition (tensorKroneckerProduct T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => tensorKroneckerProduct (S j) W, funext fun z => by simp [tensorKroneckerProduct, sum_mul], fun j => (hS j).kronecker_map_eq_trace hW, ?_⟩
  simp only [mul_identity_tensor_kronecker_product, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.value_nonneg_y_sub W)

variable [Nonempty P]

theorem IntegralCondition.le {B : (∀ p, X p) → ℚ} (h : D.IntegralCondition T r) (hB : B ≠ 0) (hle : MemExpCondition D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [sum_identity_y_sub (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [sum_identity_y_sub (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, valuation_le_gam])] at hu
  have hsum := exp_bound_label_space_geometry D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j : {j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.value_pos_label_space_geometry
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.exp_identity_y_sub j.2]
  rfl

theorem IntegralCondition.exists_integral_condition {S S' : (∀ v, Y'' v) → ℚ} (h : D.IntegralCondition T r) (h' : D.IntegralCondition W r') (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : MemExpCondition D.O S T) (hS' : MemExpCondition D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, MemExpCondition D.O (S + S') U ∧ D.IntegralCondition U (r + r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R : Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁ : D.IntegralCondition (R true) r := h.finrank_bound_protected_padic_val_rat (MaxCondition.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂ : D.IntegralCondition (R false) r' := h'.finrank_bound_protected_padic_val_rat (MaxCondition.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁ : IsRationalTensorRestriction T (R true) := IsRationalTensorRestriction.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂ : IsRationalTensorRestriction W (R false) := IsRationalTensorRestriction.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := MemExpCondition.order_dual_in_proof (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.valuation_le_mul, r₂.lam_ne_zero hW⟩, h₁.valuation_le_mul, r₁.lam_ne_zero hT⟩)
    (Bool.forall_bool.2 ⟨hS'.z_x_condition_protected_integral h₂.valuation_le_mul r₂, hS.z_x_condition_protected_integral h₁.valuation_le_mul r₁⟩)
  obtain ⟨R', hR', hres⟩ := sum_identity_of_isomorphic (W := fun _ : Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.finrank_bound_protected_padic_val_rat (hres true)).add (h₂.finrank_bound_protected_padic_val_rat (hres false))⟩

end IndepCondition

end ArithmeticProofFramework.SubIntegralTheory
