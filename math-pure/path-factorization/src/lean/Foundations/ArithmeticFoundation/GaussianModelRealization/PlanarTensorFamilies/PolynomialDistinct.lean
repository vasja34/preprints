-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.SpaceNeZero

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
variable (F : TensorValuation P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem value_ne_zero_polynomial_distinct (h0 : T ≠ 0) : sMul T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), ?_⟩
  simpa [sMul] using hx

theorem elim_le_polynomial [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, sMul (mvPolynomialIffMatrix (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (labelledTensor (sMul (mvPolynomialIffMatrix (A j) T u c) u c) (elimResidualByPow p y))) :
    s + F.g (elimResidualByPow p y) * Real.log (Fintype.card J) ≤ F.val (labelledTensor (residualByPow w T u c) (elimPlanarTensorFamilies p p y)) := by
  have chain := F.differential_eq_aeval_aeval (X := fun _ => X × I) (fun j => sMul (mvPolynomialIffMatrix (A j) T u c) u c) (elimResidualByPow p y) univ
    univ_nonempty h (Classical.arbitrary J)
  have hg : (F.g fun v : (univ : Finset (Option V)) => elimResidualByPow p y v) = F.g (elimResidualByPow p y) :=
    F.le_antisymm_log_eq (by ext b; simp)
  have hy : elimPlanarTensorFamilies p p y = elimResidualByPow p y ∘ Option.join := by
    ext (_ | _ | v) <;> rfl
  rw [hg] at chain
  rw [hy]
  refine chain.trans (F.value_nonneg_ne_iff_le (X := fun _ => (X × I) × J) Option.join _ _
    (fun o a => o.elim (if a.1.2 ∈ A a.2 then 1 else 0) fun v => if v = u ∧ c a.1.1 ∉ A a.2 then 0 else 1)
    (fun o a => o.elim ((a.1.1, w a.2 • a.1.2), a.2) fun _ => a) (fun z => ?_) _)
  have prod : (∏ v : V, if v = u ∧ c (z (some v)).1.1 ∉ A (z (some v)).2 then (0 : ℚ) else 1) =
      if c (z (some u)).1.1 ∈ A (z (some u)).2 then 1 else 0 := by
    rw [prod_eq_single u (fun v _ hvImpl => by simp [hvImpl]) (by simp)]
    simp
  rw [sum_eq_single (z (some u)).2 (fun j _ hj => ite_eq_right fun hz => hj (hz.1 _ (mem_univ _)).symm) (by simp)]
  simp only [Fintype.prod_option, Option.elim, prod, residualByPow, sMul, mvPolynomialIffMatrix, Option.join_some, Option.join_none,
    mem_univ, forall_const, Option.forall, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases hi : c (z (some u)).1.1 = (z none).1.2
  · by_cases hj : (z none).2 = (z (some u)).2
    · simp only [hi, hj, true_and, and_true, ite_true]
      split_ifs <;> simp
    · have := hinj (z (some u)).2 (z none).2 (z none).1.2
      simp only [hi, hj, false_and, ite_false, true_and]
      split_ifs with h₁ h₂ h₃ <;> first | exact absurd (this h₂ h₁ h₃.2).symm hj | simp
  · simp [hi]

theorem polynomial_distinct_planar_tensor_families [Nonempty I] [MulAction.IsPretransitive G I] (hG : MatrixAlgCondition G T u c) (h0 : T ≠ 0) {A : Finset I}
    (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R) (y' : Option V → P) :
    sMul (mvPolynomialIffMatrix A T u c) u c ≠ 0 ∧ F.val (labelledTensor (sMul T u c) y') - F.g y' * Real.log R ≤
      F.val (labelledTensor (sMul (mvPolynomialIffMatrix A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := space_ne_zero G hA hR
  choose r hT hc using hG
  let part (k : Fin R) := sMul (mvPolynomialIffMatrix {i | κ i = k} T u c) u c
  have hsum : ∑ k, part k = sMul T u c := by
    ext z
    simp only [part, sMul, mvPolynomialIffMatrix, Finset.sum_apply, mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  have hres : ∀ k, IsRationalTensorRestriction (part k) (sMul (mvPolynomialIffMatrix A T u c) u c) := by
    intro k
    refine IsRationalTensorRestriction.intermediate_field_gt (fun o a => o.elim 1 fun v => if v = u ∧ κ (c a.1) ≠ k then 0 else 1)
      (fun o a => o.elim (a.1, g k • a.2) fun v => (r (g k) v a.1, a.2)) fun z => ?_
    have prod : (∏ v : V, if v = u ∧ κ (c (z (some v)).1) ≠ k then (0 : ℚ) else 1) =
        if κ (c (z (some u)).1) = k then 1 else 0 := by
      rw [prod_eq_single u (fun v _ hvImpl => by simp [hvImpl]) (by simp)]
      simp
    simp only [Fintype.prod_option, Option.elim, prod, part, sMul, mvPolynomialIffMatrix, mem_filter, mem_univ, true_and, hc,
      hT, smul_left_cancel_iff, one_mul]
    by_cases hk : κ (c (z (some u)).1) = k
    · simp [hk, hk ▸ hκ (c (z (some u)).1)]
    · simp [hk]
  have hNeInProof : ∑ k, part k ≠ 0 := hsum ▸ value_ne_zero_polynomial_distinct u c h0
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hNeInProof
  refine ⟨(hres k).lam_ne_zero hk, ?_⟩
  have := F.infinite_place_le_log_height part y' (fun k _ => F.finrank_bound (hres k) y') hNeInProof
  rw [hsum, Fintype.card_fin] at this
  linarith

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
