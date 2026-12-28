-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.DetEqUniv
import ArithmeticFoundation.TensorValuations.LabelledTensors.ProdCoeSortLoc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory

variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → EuclideanPlane)

private theorem sum_identity_kernel (q : V → Fin m) (v : V) :
    nodeNodeDiteEqRight y (castSuccSucc q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((castSuccSucc q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold castSuccSucc
    split_ifs <;> simp [add_smul]
  simp [nodeNodeDiteEqRight, h, sum_add_distrib]

private def kernelInProof (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem polynomial_bound_kernel (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (labelledTensor (kernelInProof G) (nodeNodeDiteEqRight y)) ≤ ∑ t, F.val (labelledTensor (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.finrank_bound (T := integralInProof B) (IsRationalTensorRestriction.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.integral_in_proof B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.value_nonneg_ne_iff_le (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.eval_identity_flat_hg (labelledTensor (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (labelledTensor (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : LeadInlCarrier V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (castSuccSucc q v, v) = r q a v then 1 else 0

private theorem loc_gt_kernel : TensorFamilyValuation.Loc (fun s : LeadInlCarrier V m => nodeNodeDiteEqRight y s.1) (nodeNodeDiteEqRight y) (kernel r θ) := by
  classical
  unfold kernel
  refine TensorFamilyValuation.Loc.mul (TensorFamilyValuation.Loc.inl_mem_inr _ fun s _ => TensorFamilyValuation.ProdCoeSortCondition.det_log (p := nodeNodeDiteEqRight y s.1) fun x x' w w' hx hw => ?_)
    (TensorFamilyValuation.Loc.inl_mem_inr _ fun q _ => TensorFamilyValuation.ProdCoeSortCondition.det_log (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (castSuccSucc q v, v) (sum_identity_kernel y q v)]

private theorem iff_kernel (z : (V → Fin m) → A) (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => diteEqRight r z x s.1 s.2) ↔
      (∀ s : LeadInlCarrier V m, w s.1 = x s) ∧ ∀ q v, w (castSuccSucc q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨dite_eq_right_eq r z x, dite_eq_left_eq r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, castSuccSucc q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, dite_eq_left_eq]
    · exact (h1 ⟨(t, v), ht⟩).trans (dite_eq_right_eq r z x ⟨(t, v), ht⟩).symm

private theorem det_identity_identity_kernel (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    detEqUniv r θ G = TensorFamilyValuation.detIdentityProdCoeSortLoc (kernel r θ) (kernelInProof G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => diteEqRight r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [iff_kernel, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [TensorFamilyValuation.detIdentityProdCoeSortLoc, hK, sum_mul]
  rw [sum_comm]
  simp [detEqUniv, kernelInProof]

theorem polynomial_bound_det_eq_univ (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : detEqUniv r θ G ≠ 0) :
    F.val (labelledTensor (detEqUniv r θ G) fun s => nodeNodeDiteEqRight y s.1) ≤ ∑ t, F.val (labelledTensor (G t) y) := by
  refine le_trans ?_ (polynomial_bound_kernel y F G (value_ne_zero_det_eq_univ r θ h))
  rw [det_identity_identity_kernel]
  exact TensorFamilyValuation.polynomial_bound_prod_coe_sort_loc F.toTensorValuation (loc_gt_kernel r θ y) _

end ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
