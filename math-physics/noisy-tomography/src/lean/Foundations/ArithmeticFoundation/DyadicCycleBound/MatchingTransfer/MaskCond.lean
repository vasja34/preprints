-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.CenterInvariant
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ValElim
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.FibreNofun

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : AddMonoidAlgebraData}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w ⊕ Bool × L → F) → SubmoduleAddMonoidAlgebraFrame} {c : J → Option (Bool × Fin τ) → F}

structure SubmoduleMaskElimMaskData (D i : ℕ) (p : AddMonoidAlgebraData) (γ : ℝ) (A : Bool → (SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w ⊕ Bool × L → F) → SubmoduleAddMonoidAlgebraFrame) : Prop where
  mask : ElimConditionCenterInvariant A
  rowCond : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → hvImpl a ≤ 1
  triImpl : ∀ y : Bool × Bool × L → F, ConstVarSaturationData D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, adjoinEqTop (InlConditionElimComp a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, CutOutInWeightImpl (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * hvImpl a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def logLeFinrank {T : Type} (y : (J × SubmoduleMatchingTransfer (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma exists_two_inl {a : Bool ⊕ R → F} (h : hvImpl a ≤ 1) : ∃ t, ∀ t', InlConditionElimComp a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : hvImpl a = 2 := by simp [hvImpl, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases a_identity_sparse_compaction (a (.inl false)) with h0 | h0 <;> rcases a_identity_sparse_compaction (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [InlConditionElimComp, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [InlConditionElimComp, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [InlConditionElimComp, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma SubmoduleMaskElimMaskData.exp (h : SubmoduleMaskElimMaskData D i p γ A) : FilterExpConditionFibreNofun D i p 1 0
    (fun y : Bool × Bool × L → F => adjoinEqTop (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (FilterExpConditionFibreNofun.ack_membership h.triImpl).congr (fun _ => rfl) fun y n => ?_
  simp only [inl_eq_sum (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → SubmoduleAddMonoidAlgebraFrame) (I : ThreeSymbols → SubmoduleAddMonoidAlgebraFrame),
      ∑ t, I t * ∑ a, adjoinEqTop (InlConditionElimComp a t) * S a = ∑ a, (∑ t, I t * adjoinEqTop (InlConditionElimComp a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (adjoinEqTop ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := exists_two_inl (h.rowCond _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (adjoinEqTop (_ = t)), sum_identity_bool]
  simp only [(ht t).2 rfl _, p_iff]

lemma flat_gt {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → SubmoduleAddMonoidAlgebraFrame} {f' : X → B → SubmoduleAddMonoidAlgebraFrame} {n : X → B → Bool → ℕ}
    (h : FilterExpConditionFibreNofun D i p u m f f' n) (r : X' → X) :
    FilterExpConditionFibreNofun D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma cond_ne_inl (h : SubmoduleMaskElimMaskData D i p γ A) (C : SubmoduleMatrixArithmeticAction π) (r : J × Bool) : FilterExpConditionFibreNofun D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      adjoinEqTop (∀ b k, X (cond b (C.fderivIdentityInl r) r) (false, k) = X (cond (!b) (C.fderivIdentityInl r) r) (true, k)))
    (fun X μ => C.mvPolynomialEqAeval A X r μ) fun _ μ b => if C.fderivIdentityInl r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.fderivIdentityInl r = r
  · refine ((FilterExpConditionFibreNofun.const (m := 0) (f := fun X : J × Bool → Bool × L → F => adjoinEqTop (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl) fun _ => one_bound_add_monoid_algebra_sign_type _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [SubmoduleMatrixArithmeticAction.mvPolynomialEqAeval, n, ← mul_sum, submodule_eq_mul]
  · refine (flat_gt h.exp fun X q => X (cond q.1 (C.fderivIdentityInl r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [SubmoduleMatrixArithmeticAction.mvPolynomialEqAeval, n, ite_false, Ne, not_false_eq_true, true_and]

lemma inl_condition_iff_mask_cond (C : SubmoduleMatrixArithmeticAction π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.InlCondition) b k, X (cond b (C.fderivIdentityInl r) r) (false, k) = X (cond (!b) (C.fderivIdentityInl r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.fderivIdentityInl p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.rep_identity_center_invariant p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.p_identity_center_invariant] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.p_identity_center_invariant] using h (C.fderivIdentityInl r)]

lemma ideal_eq_inl (hk : card J ≤ 2 ^ k) (C : SubmoduleMatrixArithmeticAction π) (m : J × Bool → SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w → F) (b) :
    logLeFinrank (C.idealInProof e₁ e₂ e₃ c m) b = #{p : J × Bool | C.ToPArithmeticAction p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [SubmoduleMatrixArithmeticAction.idealInProof, inr_eq_elim e₁ e₂ e₃ hk, inr_identity_arithmetic_action e₁ e₂ e₃ hk, p_iff, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.y_distinct t])

lemma ideal_eq_inl_condition (hk : card J ≤ 2 ^ k) (C : SubmoduleMatrixArithmeticAction π) (μ : C.InlCondition → SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w → F) (b) :
    logLeFinrank (C.idealInProof e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.InlCondition, if C.fderivIdentityInl r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [ideal_eq_inl e₁ e₂ e₃ hk, card_filter, sum_pair C.conj_identity]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_identity_matching_transfer, C.rep_eq_r]
  by_cases n : C.fderivIdentityInl r = r
  · simp [n, r.2]
  · have := (C.iff_aeval_iff_y_distinct (mt (C.iff_ext_iff_conj_identity _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [SubmoduleMatrixArithmeticAction.fderivIdentityInl, this]

theorem inl_gt_gt (hk : card J ≤ 2 ^ k) (h : SubmoduleMaskElimMaskData D i p γ A) (hc : NameSpanChartKindData c π) :
    FilterExpConditionFibreNofun D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => adjoinEqTop (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => inlGt e₁ e₂ e₃ A c x y * prImpl y) fun _ y => logLeFinrank y := by
  obtain ⟨C⟩ := submodule_matrix_arithmetic_action π
  refine (((FilterExpConditionFibreNofun.inl_mem_inr fun r : C.InlCondition => cond_ne_inl h C r).comap_algebra_map (m' := card J * card L) (fun _ _ => 1) matrixBool
    (fun _ _ => SignTypeExactsCondition.ack_membership.ep_impl) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, prod_identity, inl_condition_iff_mask_cond, submodule_eq_matrix_center_invariant C]
  · simp only [ideal_gt_rep e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (ideal_eq_inl_condition e₁ e₂ e₃ hk C _)]

theorem inr_le_mul_mask_cond (hk : card J ≤ 2 ^ k) (h : ElimConditionCenterInvariant A) (hc : NameSpanChartKindData c π) {x y}
    (n : inlGt e₁ e₂ e₃ A c x y * prImpl y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * logLeFinrank y b := by
  obtain ⟨C⟩ := submodule_matrix_arithmetic_action π
  obtain ⟨m, hm, rfl⟩ := ideal_identity_center_invariant e₁ e₂ e₃ hk h hc C n
  rw [ideal_eq_inl e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.fderivIdentityInl _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, SubmoduleMatrixArithmeticAction.idealInProof, inr_eq_elim e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := prod_identity_indep (left_ne_zero_of_mul_eq_one hr)
  rw [one_identity_equivalence_loc ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.ToPArithmeticAction r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.fderivIdentityInl r, ⟨(C.iff_aeval_iff_y_distinct ne).2 t, by rw [← hm]; exact hr⟩, C.p_identity_center_invariant r⟩

theorem inr_identity_mask_cond (hk : card J ≤ 2 ^ k) (h : ElimConditionCenterInvariant A) (hc : NameSpanChartKindData c π) : ∃ ρ : J → Bool → F, ∀ x y,
    inlGt e₁ e₂ e₃ A c x y * prImpl y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := submodule_matrix_arithmetic_action π
  refine ⟨fun j s => adjoinEqTop (C.ToPArithmeticAction s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := ideal_identity_center_invariant e₁ e₂ e₃ hk h hc C n
  exact inr_identity_arithmetic_action e₁ e₂ e₃ hk C ..

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
