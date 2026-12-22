-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.GaussianRealReal
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.EtaleCoordinates
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.TendstoGt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def EuclideanSpaceInnerCondition (r : CardMonoCondition C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : CardMonoCondition (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    TagMatrixIccData r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure BelowKillAckMembershipKillData (r : CardMonoCondition C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.TagMatrixCondition u c₀
  kill : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : gaussianRealRealTaggedFunctionalRealization σ b ≤ r.ackMembership ⟨pr 0, 0⟩ ⟨u, 0⟩

structure BelowKillAckMembershipKillDataTaggedFunctionalRealization (r : CardMonoCondition C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.TagMatrixConditionTagPreorder τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - gaussianRealRealTaggedFunctionalRealization σ b ≤ r.ackMembership ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace EuclideanSpaceInnerCondition
variable {r : CardMonoCondition C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : EuclideanSpaceInnerCondition r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : PreorderSubMonotoneTagData r)
include h hc hr

private theorem exists_etale_chart : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : CardMonoCondition _ _),
    TagIioAeEqIicTheory.EtaleCoordinates r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', tagBelowKillAckMembershipKillData, gram, agree⟩ := h
  have sq : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨tagBelowKillAckMembershipKillData, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩

theorem ack_membership_eq_exp (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.ackMembership ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', chartImpl, -, sq, -⟩ := exists_etale_chart h hc hr
  rw [← hr j, chartImpl.ack_membership_eq_exp j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]

theorem rel_eq_enn_real_aeval_eq_range (j : J) (c b : ℝ) : ρ.M.rel (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianRealRealTaggedFunctionalRealization √(G j j) b) := by
  obtain ⟨q, ξ, r', chartImpl, -, -, norm⟩ := exists_etale_chart h hc hr
  rw [chartImpl.rel_eq_enn_real_aeval_eq_range, norm]

theorem rel_eq_enn_real_below_kill_ack_membership_kill_data (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
    (a b : ℝ) : ρ.M.rel (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.aevalEqRange ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariateGaussianTail p q s a b) := by
  obtain ⟨_, ξ, r', chartImpl, gram, sq, -⟩ := exists_etale_chart h hc hr
  exact chartImpl.rel_eq_enn_real_below_kill_ack_membership_kill_data ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b

theorem matrix_eq_mul_below_kill_ack_membership_kill_data (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.matrixConvexHullPerimeters (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', chartImpl, -, -, norm⟩ := exists_etale_chart h hc hr
  rw [chartImpl.matrix_eq_mul_below_kill_ack_membership_kill_data j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem matrix_eq_mul_tagged_functional_realization (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.matrixConvexHullPerimeters (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      expMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', chartImpl, -, -, norm⟩ := exists_etale_chart h hc hr
  rw [chartImpl.matrix_eq_mul_tagged_functional_realization j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem ack_membership_eq_exp_below_kill_ack_membership_kill_data (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.ackMembership ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', chartImpl, -, sq, -⟩ := exists_etale_chart h hc hr
  rw [← hc j, chartImpl.ack_membership_eq_exp j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]

theorem rel_bound_below_kill_ack_membership_kill_data (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', chartImpl, -⟩ := exists_etale_chart h hc hr
  exact chartImpl.rel_bound_below_kill_ack_membership_kill_data ρ j hy c hε

omit h hc hr in
private theorem le_sup_right_le_below_kill_ack_membership_kill_data (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.is_glb_eq_mul _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

private theorem chart_exists_etale_chart_le (hs : r.LocSubmoduleConditionScalarSubmoduleMaps) (j : J) {b : ℝ} {u : C} (below : r.TagMatrixCondition u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', chartImpl, -⟩ := exists_etale_chart h hc hr
  refine (ρ.is_glb_identity hs _ _ _ _).2 ?_
  rintro _ ⟨b'', hbImpl, rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between hbImpl
  have submoduleBelowKillAckMembershipKillData : ρ.M.CondSuccCondition atTop (fun _ => ρ.U ⟨u, c⟩) fun y : ℝ => ρ.K ⟨pr j y, -(y * b')⟩ := by
    refine TagIioAeEqIicTheory.at_top_gt_tendsto_gt ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [TagIioAeEqIicTheory.ack_membership_eq_exp_tendsto_gt hs, (by ring : c - y * (b - b') = c - -(y * b') + -(y * b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y => by
    simpa [PreorderSubMonotoneTagData.low, univ_fin2] using ρ.low_bound_reindex below c ![⟨r₀, 0⟩, ⟨pr j y, -(y * b')⟩]
  exact ρ.M.e_real_le_deg (((MeasuredSubmoduleSystem.CondSuccCondition.lam_in_proof_left_mem_icc_dist_comm (.of_forall plain)).inf_idem_gt submoduleBelowKillAckMembershipKillData).trans
    ((MeasuredSubmoduleSystem.CondSuccCondition.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun _ => TagIioAeEqIicTheory.sup_comm_sup_inf_assoc_of_le_le)).trans (chartImpl.at_top_gt_etale_coordinates ρ j c hb)))

theorem sup_le_below_eq (hs : r.LocSubmoduleConditionScalarSubmoduleMaps) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : BelowKillAckMembershipKillData r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (chart_exists_etale_chart_le h hc hr ρ hs j hu.below hu.kill c) (le_sup_right_le_below_kill_ack_membership_kill_data ρ j c b)
  have len : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c * r.ackMembership ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.rel_identity, ρ.rel_eq_enn_real_reindex, TagIioAeEqIicTheory.ack_membership_eq_exp_tendsto_gt hs, sub_zero, hr]
  have sum_mem_submodule_fin_inf := TagIioAeEqIicTheory.rel_le_enn_real_tendsto_gt ρ.M.toMeasuredSubmoduleSystem le_sup_right le (rel_eq_enn_real_aeval_eq_range h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (TagIioAeEqIicTheory.ack_membership_nonneg r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at sum_mem_submodule_fin_inf
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 sum_mem_submodule_fin_inf))

omit h hr in
private theorem root_iff_plain_le (hs : r.LocSubmoduleConditionScalarSubmoduleMaps) (j : J) {b b' : ℝ} (hb : b < b') {τ : R} (below : r.TagMatrixConditionTagPreorder τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have rootIffDirectedE : ∀ y ≥ (0 : ℝ), ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c - y * b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.is_glb_eq_mul _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain : ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using rootIffDirectedE 0 le_rfl
  have submoduleBelowKillAckMembershipKillData : ρ.M.CondSuccCondition atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine TagIioAeEqIicTheory.at_top_gt_tendsto_gt ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [TagIioAeEqIicTheory.ack_membership_eq_exp_tendsto_gt hs, (by ring : c - y * (b' - b) = c - y * b' - 0 + y * b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [PreorderSubMonotoneTagData.high, univ_fin2] using ρ.tag_is_glb_le below 0 ![⟨c₀, c⟩, ⟨pc j y, c - y * b'⟩]
  have is_open_mem_target : ρ.M.CondSuccCondition atTop (fun _ => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b')
      fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (MeasuredSubmoduleSystem.CondSuccCondition.lam_in_proof_left_mem_icc_dist_comm ((eventually_ge_atTop 0).mono rootIffDirectedE)).trans
      (((MeasuredSubmoduleSystem.CondSuccCondition.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun _ => le_rfl)).inf_idem_gt submoduleBelowKillAckMembershipKillData).submodule_eq_top (.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun _ => le_rfl)))
  exact ρ.M.e_real_le_deg (((MeasuredSubmoduleSystem.CondSuccCondition.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun _ => plain)).inf_idem_gt is_open_mem_target).trans
    (.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun y => TagIioAeEqIicTheory.inf_comm_sup_comm_le (trace y))))

private theorem lim_tendsto_gt_gt (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * gaussianRealRealTaggedFunctionalRealization √(G j j) b)) :
    ρ.M.CondSuccCondition (𝓝[>] b) (fun _ => Y) fun b' => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((TagIioAeEqIicTheory.tendsto_gt_tagged_functional_realization (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c * gaussianRealRealTaggedFunctionalRealization √(G j j) b)
  refine .tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact TagIioAeEqIicTheory.rel_le_enn_real_tendsto_gt ρ.M.toMeasuredSubmoduleSystem (le_sup_right_le_below_kill_ack_membership_kill_data ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (TagIioAeEqIicTheory.value_nonneg_tendsto_gt _ _)) (rel_eq_enn_real_aeval_eq_range h hc hr ρ j c b')

theorem above_below_eq (hs : r.LocSubmoduleConditionScalarSubmoduleMaps) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : BelowKillAckMembershipKillDataTaggedFunctionalRealization r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb : b < b') => root_iff_plain_le hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb : b < b') => ρ.univ_in_proof_reindex ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len : ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c * gaussianRealRealTaggedFunctionalRealization √(G j j) b) := by
    have trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [PreorderSubMonotoneTagData.high] using ρ.tag_is_glb_le hτ.below 0 fun _ : Unit => ⟨c₀, c⟩
    have plain : r.ackMembership ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using ack_membership_eq_exp h hc hr j le_rfl c 0
    have split := TagIioAeEqIicTheory.rel_identity_tendsto_gt ρ.M.toMeasuredSubmoduleSystem trace
    rw [ρ.rel_eq_enn_real_reindex, ρ.rel_eq_enn_real_reindex, plain, TagIioAeEqIicTheory.ack_membership_eq_exp_tendsto_gt hs, sub_zero, ← hc j] at split
    rw [ρ.M.rel_identity, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (TagIioAeEqIicTheory.ack_membership_nonneg r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.e_real_le_deg ((lim_tendsto_gt_gt h hc hr ρ j hj above len).trans (.lam_in_proof_left_mem_icc_dist_comm (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.e_real_le_deg ((lim_tendsto_gt_gt h hc hr ρ j hj mono (rel_eq_enn_real_aeval_eq_range h hc hr ρ j c b).le).trans
      (.lam_in_proof_left_mem_icc_dist_comm (eventually_mem_nhdsWithin.mono above))))

end EuclideanSpaceInnerCondition
end ArithmeticProofFramework.FlatRealization
