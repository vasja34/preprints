-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import TensorFoundation.TensorValuationMetrics.CommProdSum

@[expose] public section

open Finset MulUnusedSectionVarsTheory ValuationSubringInProof

namespace ArithmeticProofFramework.SpaceAnalyticAtCondition



variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]

structure PosMatrixSubData (φ : DerivationConstLinOrdCases K V → ℝ) (𝒲 : Set (DerivationConstLinOrdCases K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (matrixSubIsClosedIInter (cjImpl f w.1.f)) ≤ w.2

noncomputable def lift (φ : DerivationConstLinOrdCases K V → ℝ) (𝒲 : Set (DerivationConstLinOrdCases K (V ⊕ J) × ℝ)) (U : DerivationConstLinOrdCases K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (matrixSubIsClosedIInter (cjImpl f (kroneckerMapEqTrace U.f w.1.f))) / w.2}

variable {φ : DerivationConstLinOrdCases K V → ℝ} {𝒲 : Set (DerivationConstLinOrdCases K (V ⊕ J) × ℝ)}

theorem PosMatrixSubData.small (hw : PosMatrixSubData φ 𝒲) (h : SubmoduleAddSubmonoid φ) (U : DerivationConstLinOrdCases K (V ⊕ J)) (hU : U ≼ 1) {w} (hm : w ∈ 𝒲) (f) :
    φ (matrixSubIsClosedIInter (cjImpl f (kroneckerMapEqTrace U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := exists_inr_inl ((hU.mul (MeasureSubgroupEquivCondition.refl_impl w.1.f)).trans (MeasureSubgroupEquivCondition.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.finrank_bound hf).trans (hw.le w hm f')

theorem PosMatrixSubData.matrix_le_lift (hw : PosMatrixSubData φ 𝒲) (h : SubmoduleAddSubmonoid φ) (U : DerivationConstLinOrdCases K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (matrixSubIsClosedIInter (cjImpl f (kroneckerMapEqTrace U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.infinite_place_le_log_height (fun y => cjImpl f (kroneckerMapEqTrace (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (matrixSubIsClosedIInter fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [cjImpl, kroneckerMapEqTrace]
    rw [sum_comm]
    simp
  · convert default_prod_mul_distrib_gt U.f y (1 : DerivationConstLinOrdCases K (V ⊕ J)).f (fun _ => ()) one_ne_zero

theorem PosMatrixSubData.lift_iff (hw : PosMatrixSubData φ 𝒲) (U : DerivationConstLinOrdCases K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (matrixSubIsClosedIInter (cjImpl f (kroneckerMapEqTrace U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f

theorem PosMatrixSubData.exp_len (hw : PosMatrixSubData φ 𝒲) (h : SubmoduleAddSubmonoid φ) : ProjectiveVarietiesConditionSubIsClosedIInter (lift φ 𝒲) where
  mono S T H := hw.lift_iff _ fun w hm f => by
    obtain ⟨f', hf⟩ := exists_inr_inl (H.mul (MeasureSubgroupEquivCondition.refl_impl w.1.f)) f
    exact (h.finrank_bound hf).trans (hw.matrix_le_lift h T hm f')
  add X _ F G := hw.lift_iff _ fun w hm f => by
    have : cjImpl f (kroneckerMapEqTrace (F + G) w.1.f) = cjImpl f (kroneckerMapEqTrace F w.1.f) + cjImpl f (kroneckerMapEqTrace G w.1.f) :=
      funext fun x => by simp [cjImpl, kroneckerMapEqTrace, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (matrixSubIsClosedIInter t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.matrix_le_lift h (matrixSubIsClosedIInter F) hm f, hw.matrix_le_lift h (matrixSubIsClosedIInter G) hm f]
  zero X _ := by
    refine le_antisymm (hw.lift_iff _ fun w hm f => ?_) ?_
    · have : cjImpl f (kroneckerMapEqTrace (0 : (V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [cjImpl, kroneckerMapEqTrace]
      exact le_trans (le_of_eq (congrArg (fun t => φ (matrixSubIsClosedIInter t)) this)) (by simp [h.zero])
    · simpa using (h.value_nonneg_labelled_tensor _).trans (hw.matrix_le_lift h _ hw.one 0)

theorem PosMatrixSubData.lift_eq_one (hw : PosMatrixSubData φ 𝒲) (h : SubmoduleAddSubmonoid φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.lift_iff _ fun w hm f => by simpa using hw.small h 1 (MeasureSubgroupEquivCondition.refl_impl _) hm f) ?_
  have := hw.matrix_le_lift h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.log_bound_is_closed_i_inter_prod_p_unit _ (fun _ => ((), ())) ?_).trans this
  show (∑ t : J → Unit × Unit, (∏ j, 1 : K) * (1 * 1)) ≠ 0
  simp

theorem PosMatrixSubData.lift_bound_label_space_geometry (hw : PosMatrixSubData φ 𝒲) (h : SubmoduleAddSubmonoid φ) {w} (hm : w ∈ 𝒲) (U : DerivationConstLinOrdCases K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) := by
  refine hw.lift_iff _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := exists_inr_inl (S := kroneckerMapEqTrace (kroneckerMapEqTrace w.1.f U.f) w'.1.f)
    (T := kroneckerMapEqTrace (kroneckerMapEqTrace (1 : DerivationConstLinOrdCases K (V ⊕ J)).f U.f) (kroneckerMapEqTrace w.1.f w'.1.f))
    (MeasureSubgroupEquivCondition.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _ * _ * _ = 1 * _ * (_ * _)
      ring) f
  refine (h.finrank_bound hf).trans ((hw.matrix_le_lift h (1 * U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring

theorem PosMatrixSubData.lift_bound_pos_matrix_sub_data (hw : PosMatrixSubData φ 𝒲) (h : SubmoduleAddSubmonoid φ) (T : DerivationConstLinOrdCases K V) (U : DerivationConstLinOrdCases K (V ⊕ J)) :
    lift φ 𝒲 (matrixSubIsClosedIInter (natDegreeEqQ J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) := by
  refine hw.lift_iff _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exists_inr_inl (T := kroneckerMapEqTrace (natDegreeEqQ J T.f) (kroneckerMapEqTrace (1 * U).f w.1.f)) (S := kroneckerMapEqTrace (kroneckerMapEqTrace (natDegreeEqQ J T.f) U.f) w.1.f)
    (MeasureSubgroupEquivCondition.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _ * _ * _ = _ * (1 * _ * _)
      rw [one_mul, mul_assoc]) f
  refine (h.finrank_bound hf).trans ?_
  rw [sum_identity_comm_prod_sum, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.matrix_le_lift h _ hm _) (h.value_nonneg_labelled_tensor _)

theorem PosMatrixSubData.lift_bound_sub_mul (hw : PosMatrixSubData φ 𝒲) (h : SubmoduleAddSubmonoid φ) (T : DerivationConstLinOrdCases K V) (U : DerivationConstLinOrdCases K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (matrixSubIsClosedIInter (natDegreeEqQ J T.f) * U) := by
  classical
  rcases (h.value_nonneg_labelled_tensor T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.exp_len h).value_nonneg_labelled_tensor _
  have hT : T.f ≠ 0 := fun e => by
    have : φ T = 0 := (congrArg (fun t => φ (matrixSubIsClosedIInter t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.lift_iff _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exists_inr_inl (S := kroneckerMapEqTrace (natDegreeEqQ J T.f) (kroneckerMapEqTrace (1 * U).f w.1.f)) (T := kroneckerMapEqTrace (kroneckerMapEqTrace (natDegreeEqQ J T.f) U.f) w.1.f)
    (MeasureSubgroupEquivCondition.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _ * (1 * _ * _) = _ * _ * _
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.finrank_bound hf).trans (hw.matrix_le_lift h (matrixSubIsClosedIInter (natDegreeEqQ J T.f) * U) hm f')
  rw [sum_identity_comm_prod_sum, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simpa using this

theorem PosMatrixSubData.exists_exp_matrix (hw : PosMatrixSubData φ 𝒲) (h : SubmoduleAddSubmonoid φ) : ∃ φ' : DerivationConstLinOrdCases K (V ⊕ J) → ℝ, SubmoduleAddSubmonoid φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : DerivationConstLinOrdCases K V, φ' (matrixSubIsClosedIInter (natDegreeEqQ J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.exp_len h).aeval_identity_sub_is_closed_i_inter (hw.lift_eq_one h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T : DerivationConstLinOrdCases K V, r = (φ T, 1, 1, matrixSubIsClosedIInter (natDegreeEqQ J T.f)) ∨
      r = (1, matrixSubIsClosedIInter (natDegreeEqQ J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.lift_bound_label_space_geometry h hm U, hw.lift_bound_sub_mul h T U, hw.lift_bound_pos_matrix_sub_data h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)

theorem elim_equiv {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) : MeasureSubgroupEquivCondition (natDegreeEqQ J (cjImpl f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0) * (∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right hvImpl), zero_mul]

end ArithmeticProofFramework.SpaceAnalyticAtCondition
