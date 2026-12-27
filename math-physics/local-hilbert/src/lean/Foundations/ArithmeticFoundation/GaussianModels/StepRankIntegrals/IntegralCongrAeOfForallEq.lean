-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.GaussianRealSub
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.FromColsIntervalIntegrableConst

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 FromColsISupSumTheory


universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem dite_eq_left_of_fintype_gt {N : Type} [CoordinateAlphabet N] [DecidableEq N] (F : PartitionPath N → M.F) (s : FilteredColumnSystem N ρ κ) :
    integratedColumnRank F s = jd s.v (fun i => F (s.x i)) s.β := by
  rw [integratedColumnRank, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hvImpl : GaussianRealCondition v)
include hm hvImpl
theorem integrable_in_proof_integral_congr_ae_of_forall_eq (y : κ → M.F) (β : κ → ℝ) : Integrable (stepCard v y β) :=
  step_identity_bot_lt_step hm hvImpl y β ▸ L2Filtration.integrable_gt_step_step_gt _
theorem nat_abs_identity_integral_congr_ae_of_forall_eq (y : κ → M.F) (β : κ → ℝ) : jd v y β = jd v (fun i => (y i).shift (β i)) 0 := by
  rw [step_identity_eq_bot_lt_step hm hvImpl, step_identity_eq_bot_lt_step hm hvImpl]
  congr 1
  ext1
  funext b
  simp only [step_identity_step_rank_integrals, L2Filtration.nat_abs_eq_step, Pi.zero_apply, sub_zero]
private theorem sub_le_dist_integral_congr_ae_of_forall_eq (y y' : κ → M.F) (β : κ → ℝ) : jd v y β - jd v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => RealValuedLattice.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    L2Filtration.integrable_gt_rel_step_gt ((y i).shift (β i)) ((y' i).shift (β i))
  calc jd v y β - jd v y' β = ∫ b, (stepCard v y β b - stepCard v y' β b) :=
        (integral_sub (integrable_in_proof_integral_congr_ae_of_forall_eq hm hvImpl y β) (integrable_in_proof_integral_congr_ae_of_forall_eq hm hvImpl y' β)).symm
    _ ≤ ∫ b, ∑ i, RealValuedLattice.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((integrable_in_proof_integral_congr_ae_of_forall_eq hm hvImpl y β).sub (integrable_in_proof_integral_congr_ae_of_forall_eq hm hvImpl y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (sub_le_rel v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← L2Filtration.dist_identity_matrix_identity (y i) (y' i) (β i)]
        exact L2Filtration.rel_le_dist_step_gt (L := M.Sub Unit) hm ((y i).shift (β i)) ((y' i).shift (β i))
theorem sub_le_dist_step_rank_integrals (y y' : κ → M.F) (β : κ → ℝ) : |jd v y β - jd v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨sub_le_dist_integral_congr_ae_of_forall_eq hm hvImpl y y' β, by simpa only [dist_comm] using sub_le_dist_integral_congr_ae_of_forall_eq hm hvImpl y' y β⟩
theorem mul_identity_integral_congr_ae_of_forall_eq (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * jd v y β := by
  rw [step_identity_eq_bot_lt_step hm hvImpl, step_identity_eq_bot_lt_step hm hvImpl, mul_identity_bot_lt_step, L2Filtration.mul_identity_matrix_identity]
theorem convex_on_univ (y : κ → M.F) : ConvexOn ℝ Set.univ (jd v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := L2Filtration.measure_identity_integral_mono_ae_le
    (step_bound_in_proof_bot_lt_step hvImpl y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [L2Filtration.add_identity, L2Filtration.mul_identity_matrix_identity, L2Filtration.mul_identity_matrix_identity, ← step_identity_eq_bot_lt_step hm, ← step_identity_eq_bot_lt_step hm, ← step_identity_eq_bot_lt_step hm] at le
end

theorem max_identity_integral_congr_ae_of_forall_eq (hm : M.mass = 1) (y y' : M.F) (ϑ : ℝ) :
    jd (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂ L2Filtration.jointRankMeasure y y' := by
  have hvImpl : GaussianRealCondition (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have submodule_system_eq_u : ∀ U : M.Sub Unit, SubmoduleSystem.Sub.columnImage (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (SubmoduleSystem.Sub.matrix_eq_s U)
  have measurableGtENNReal : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [step_identity_eq_bot_lt_step hm hvImpl, L2Filtration.firstMoment, L2Filtration.measure_ext_of_ici_eq _ (μ := (L2Filtration.jointRankMeasure y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map measurableGtENNReal.aemeasurable (by fun_prop)]
  have step : (subBotLtStep hvImpl (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (step_identity_step_rank_integrals hvImpl _ _ b).trans ?_
    simp only [columnSpan, submodule_system_eq_u, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := L2Filtration.jointRankMeasure y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, L2Filtration.joint_rank_measure_ici_prod_ici, L2Filtration.measure_eq_step_mem_lp_gt_measure,
    L2Filtration.measure_eq_step_l2_filtrations] at union
  rw [map_measureReal_apply measurableGtENNReal measurableSet_Ici, pre, step, sup_comm (y'.step (b - ϑ)) (y.step b)]
  linarith [RealValuedLattice.val_sup_add_val_inf (y.step b) (y'.step (b - ϑ))]
theorem matrix_eq_sum_integral_congr_ae_of_forall_eq [DecidableEq ρ] (hm : M.mass = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    jd (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).firstMoment + β j) := by
  have e : ∀ j, (y j).firstMoment + β j = ((y j).shift (β j)).firstMoment := fun j => by
    rw [L2Filtration.nat_abs_eq_add, show totalRank (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [L2Filtration.step_identity_step_gt]
  rw [← integral_finsetSum _ fun j _ => L2Filtration.integrable_gt_step_step_gt _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepCard, matrix_eq_sum_matrix_eq_inl, Finset.sum_sub_distrib, show totalRank (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem tendsto_gt_elim {I : Type*} (l : Filter I) {A : Type} (M : I → FiniteMassSubmoduleSystem.{u} K) (hM : ∀ i, (M i).mass = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteMassSubmoduleSystem.{u} K) (hN : N.mass = 1) (z : A → N.F) (sumLeMul : ∀ a b, (z a).rankMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      GaussianRealCondition v → Tendsto (fun i => jd v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (jd v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (columnSpan v fun k => (a k).elim ⊤ (subGaussianRealSub (y i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (columnSpan v fun k => (a k).elim ⊤ (subGaussianRealSub z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : FiniteMassSubmoduleSystem.{u} K} (x : A → P.F), FiniteMassSubmoduleSystem.rank (columnSpan v fun k => (a k).elim ⊤ (subGaussianRealSub x)) =
      stepFromColsIntervalIntegrableConst v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [stepFromColsIntervalIntegrableConst]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, subGaussianRealSub, L2Filtration.step_eq_bot]
  simp only [read]
  refine tendsto_gt_from_cols_interval_integrable_const (fun i => antitone_step _ _ _) (antitone_step _ _ _)
    (continuous_at_step _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, L2Filtration.step_eq_bot, hc.le]
    · exact L2Filtration.continuous_at_gt_step _ (by simpa [a', hk] using sumLeMul _ _)
  · simp only [fun i => step_eq_card (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      step_eq_card hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (matrix_from_cols_from_cols_interval_integrable_const v)).sub (h _ a' _ (matrix_from_cols_from_cols_interval_integrable_const v))).const_sub _

section Laws
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {M : FiniteMassSubmoduleSystem.{u} ℚ} (hm : M.mass = 1) (Q : PartitionPath N → Prop)
  (F : PartitionPath N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem elim_identity_integral_congr_ae_of_forall_eq {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : FilteredColumnSystem N ρ κ)
    (s' : FilteredColumnSystem N ρ' κ') (b : ℝ) : stepCard t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      stepCard s.v (fun i => F (s.x i)) s.β b + stepCard s'.v (fun i => F (s'.x i)) s'.β b +
        (FiniteMassSubmoduleSystem.rank (columnSpan t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (F (s.x i)).step (b - s.β i)) +
            FiniteMassSubmoduleSystem.rank (columnSpan s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [stepCard, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem add_identity_integral_congr_ae_of_forall_eq {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FilteredColumnSystem N ρ κ)
    (s' : FilteredColumnSystem N ρ' κ') (h : s.IsAdmissible Q) (h' : s'.IsAdmissible Q) :
    integratedColumnRank F (s.directSum s') = integratedColumnRank F s + integratedColumnRank F s' := by
  rw [dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt, jd, jd, jd,
    ← integral_add (integrable_in_proof_integral_congr_ae_of_forall_eq hm h.2 _ _) (integrable_in_proof_integral_congr_ae_of_forall_eq hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (elim_identity_integral_congr_ae_of_forall_eq F _ s s' b).trans ?_)
  rw [show (s.directSum s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, matrix_eq_inl_direct_sum]
  simp
theorem card_matrix_le {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FilteredColumnSystem N ρ κ)
    (s' : FilteredColumnSystem N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.IsAdmissible Q)
    (h' : s'.IsAdmissible Q) (e : p * p' = 1) (e' : p' * p = 1) (hvImpl : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integratedColumnRank F s' ≤ integratedColumnRank F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt]
  refine integral_mono (integrable_in_proof_integral_congr_ae_of_forall_eq hm h'.2 _ _) (integrable_in_proof_integral_congr_ae_of_forall_eq hm h.2 _ _) fun b => ?_
  rw [stepCard, stepCard, card, hvImpl, Matrix.mul_assoc, ← mul_identity_matrix_eq_inl]
  refine sub_le_sub_right ((sub_bound_matrix_eq_inl _ _).trans (pow_le_pow_left_succ_le_succ_le (mul_bound_in_proof_matrix_eq_inl _ _ fun i i' hNeInProof => ?_))) _
  rw [(hq i i' hNeInProof).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' hNeInProof).2 b)
theorem add_identity_integral_add_le {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FilteredColumnSystem N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem N ρ' κ') (h : s.IsAdmissible Q) (h' : s'.IsAdmissible Q) (h'' : (s.blockUpperTriangular w s').IsAdmissible Q) :
    integratedColumnRank F (s.directSum s') ≤ integratedColumnRank F (s.blockUpperTriangular w s') := by
  rw [add_identity_integral_congr_ae_of_forall_eq hm Q F s s' h h', dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt, jd, jd, jd,
    ← integral_add (integrable_in_proof_integral_congr_ae_of_forall_eq hm h.2 _ _) (integrable_in_proof_integral_congr_ae_of_forall_eq hm h'.2 _ _)]
  refine integral_mono ((integrable_in_proof_integral_congr_ae_of_forall_eq hm h.2 _ _).add (integrable_in_proof_integral_congr_ae_of_forall_eq hm h'.2 _ _))
    (integrable_in_proof_integral_congr_ae_of_forall_eq hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (elim_identity_integral_congr_ae_of_forall_eq F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (inl_le_matrix s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem add_eq_card_integral_congr_ae_of_forall_eq [DecidableEq ρ] (s : FilteredColumnSystem N ρ κ) (c : ℝ) (h : s.IsAdmissible Q) :
    integratedColumnRank F (s.withShifts fun i => s.β i + c) = integratedColumnRank F s + Fintype.card ρ * c := by
  have hvImpl : GaussianRealCondition s.v := h.2
  rw [dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt, step_identity_eq_bot_lt_step hm hvImpl, mul_comm, ← sub_eq_card_bot_lt_step hm, ← L2Filtration.nat_abs_eq_add, ← add_eq_nat_abs]
  exact step_identity_eq_bot_lt_step hm hvImpl _ _
theorem integral_congr_ae_of_forall_eq_step_rank_integrals [DecidableEq κ] (s : FilteredColumnSystem N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integratedColumnRank F (s.scaleAndShiftColumn i q 0) = integratedColumnRank F s := by
  rw [dite_eq_left_of_fintype_gt, dite_eq_left_of_fintype_gt]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepCard, columnSpan, FilteredColumnSystem.scaleAndShiftColumn, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using matrix_eq_mul_matrix_eq_inl (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end ArithmeticProofFramework
