-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GramRead
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.UnivInductionOnGt
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.SubBotLeMonoIntervalIntegralData

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} {A : InjectiveIdentityMatrixAgreeTagData r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem aeval_iff_identity_sub_bound (x : PartitionPath BinaryIndex) : aevalIffEvalIff x 0 = PartitionPath.zero := ite_eq_left le_rfl

theorem arithmetic_action_aeval_identity (h : MatrixMoveTagData r) (A : InjectiveIdentityMatrixAgreeTagData r I) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition A.r (fun (_ : Bool) y => A.pc (aevalIffEvalIff x y)) (fun _ y => A.pr (aevalIffEvalIff x y))
      fun _ _ => PartitionPath.entropyProfilePairing I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.value_nonneg_matrix
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨aevalIffEvalIff x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aevalIffEvalIff x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.aeval_iff_eval_iff _) fun _ => hx.aeval_iff_eval_iff _).trans (hN b a m)⟩

abbrev submoduleMatrixStep (ρ : PreorderSubMonotoneTagData A.r) : ρ.Sub Unit := ρ.K ⟨A.pr PartitionPath.zero, 0⟩
abbrev u0Impl (ρ : PreorderSubMonotoneTagData A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc PartitionPath.zero, c⟩
abbrev step1Impl (ρ : PreorderSubMonotoneTagData A.r) (x : PartitionPath BinaryIndex) (c b : ℝ) : ρ.Sub Unit :=
  ρ.aevalEqRange ⟨A.pr PartitionPath.zero, 0⟩ (fun y => A.pc (aevalIffEvalIff x y)) c b
def AevalIffInjectiveIdentityCondition (A : InjectiveIdentityMatrixAgreeTagData r I) (u : A.C) : Prop :=
  u = A.pc PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBoundAevalIff I x ∧ u = A.injectiveIdentity x b

section cut
variable {C R : Type} {r : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem trace_eq_zero_matrix_identity : ρ.K k₀ ≤ ρ.aevalEqRange k₀ γ c b :=
  (ρ.is_glb_eq_mul k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem le_rfl_zero_mul_le {y : ℝ} (hy : 0 ≤ y) : ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.is_glb_eq_mul k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem zero_mul_sub_zero_le : ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using le_rfl_zero_mul_le ρ k₀ γ c b le_rfl
end cut

theorem unfold_eq_in_proof_eval_distinct_condition (b : ℝ) : gaussianRealRealTaggedFunctionalRealization 0 b = if b ≤ 0 then 1 else 0 := by
  rw [gaussianRealRealTaggedFunctionalRealization]
  split_ifs with hb <;> simp [hb]

variable (ρ : PreorderSubMonotoneTagData A.r)

theorem submodule_matrix_bound_step (x : PartitionPath BinaryIndex) (c b : ℝ) : step1Impl ρ x c b ≤ u0Impl ρ c ⊔ submoduleMatrixStep ρ := by
  simpa only [aeval_iff_identity_sub_bound] using zero_mul_sub_zero_le ρ ⟨A.pr PartitionPath.zero, 0⟩ (fun y => A.pc (aevalIffEvalIff x y)) c b

theorem submodule_matrix_identity_step (h : MatrixMoveTagData r) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (b : ℝ) :
    (∃ u, AevalIffInjectiveIdentityCondition A u ∧ ∀ c, step1Impl ρ x c b = ρ.U ⟨u, c⟩ ⊔ submoduleMatrixStep ρ) ∨ ∀ c, step1Impl ρ x c b = submoduleMatrixStep ρ := by
  have hc : ∀ _ : Bool, A.pc (aevalIffEvalIff x 0) = A.pc PartitionPath.zero := fun _ => by rw [aeval_iff_identity_sub_bound]
  have hr : ∀ _ : Bool, A.pr (aevalIffEvalIff x 0) = A.pr PartitionPath.zero := fun _ => by rw [aeval_iff_identity_sub_bound]
  rcases (value_nonneg_value_eq_zero I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (step1Impl ρ x c b) (submoduleMatrixStep ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(arithmetic_action_aeval_identity h A hx).rel_eq_enn_real_aeval_eq_range hc hr ρ true c b, ← h₀, Real.sqrt_zero, unfold_eq_in_proof_eval_distinct_condition]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (submodule_matrix_bound_step ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (trace_eq_zero_matrix_identity ρ _ _ c b) (submodule_matrix_bound_step ρ x c b)
      have one := (arithmetic_action_aeval_identity h A hx).ack_membership_eq_exp hc hr true le_rfl c 0
      rw [aeval_iff_identity_sub_bound] at one
      rw [ρ.M.rel_identity, ρ.rel_eq_enn_real_reindex, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (trace_eq_zero_matrix_identity ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < valuationBoundAevalIff I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((arithmetic_action_aeval_identity h A hx).sup_le_below_eq hc hr ρ A.matrixTagMatrixIccData true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem scalar_column_image_strict_bound (h : MatrixMoveTagData r) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, AevalIffInjectiveIdentityCondition A u ∧
    ∀ c, columnImage v (step1Impl ρ x c b) ⊔ pow σ (submoduleMatrixStep ρ) = columnImage w (ρ.U ⟨u, c⟩) ⊔ pow σ (submoduleMatrixStep ρ) := by
  rcases submodule_matrix_identity_step ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, scalar_column_image_identity, sup_assoc, sup_eq_right.2 (scalar_column_image_bound _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, scalar_column_image_eq_bot, bot_sup_eq, sup_eq_right.2 (scalar_column_image_bound _ _)]

theorem rel_identity_card_eq_linear_map {C R : Type} [Preorder C] [Preorder R] {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (det_ne_zero_trunc_comap_eq w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.rel_identity, ← matrix_identity_support_le_card]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def sub_polynomial_matrix_congruence (ρ : PreorderSubMonotoneTagData A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (u0Impl ρ c ⊔ submoduleMatrixStep ρ)

def subStep (ρ : PreorderSubMonotoneTagData A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  det_ne_zero_trunc_comap_eq w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (submoduleMatrixStep ρ)

section subStep
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem rel_eq_enn_real_rel_card_bound (c : ℝ) : ρ.M.rel (subStep ρ u w c) (pow σ (submoduleMatrixStep ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [subStep, rel_identity_card_eq_linear_map, ← A.matrixTagMatrixIccData.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem rel_eq_enn_real_step (hu : ∀ i, AevalIffInjectiveIdentityCondition A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (subStep ρ u w c ⊔ sub_polynomial_matrix_congruence ρ σ c') (pow σ (submoduleMatrixStep ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : subStep ρ u w c ⊔ sub_polynomial_matrix_congruence ρ σ c' = det_ne_zero_trunc_comap_eq (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc PartitionPath.zero, c'⟩) ⊔ pow σ (submoduleMatrixStep ρ) := by
    rw [subStep, sub_polynomial_matrix_congruence, le_antisymm_sup_le_eq, Sum.comp_elim, matrix_identity_function, ← sup_sup_distrib_right, ← matrix_identity_preorder_block_theory (u0Impl ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc PartitionPath.zero, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc PartitionPath.zero, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, rel_identity_card_eq_linear_map, ← ENNReal.ofReal_coe_nnreal, tags, A.matrixTagMatrixIccData.col, A.extend_cond_eq_exp u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end subStep

variable (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ)

def cardBoundLabelSpaceGeometry (β c : ℝ) : ρ.Sub σ := (det_ne_zero_trunc_comap_eq v fun i => step1Impl ρ (x i) c (β - β₀ i)) ⊔ pow σ (submoduleMatrixStep ρ)

def relCardBound (β : ℝ) : ℝ := (ρ.M.rel (cardBoundLabelSpaceGeometry ρ v x β₀ β 0) (pow σ (submoduleMatrixStep ρ))).toReal

omit [DecidableEq σ] in
theorem step_bound_in_proof_max_bound {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : cardBoundLabelSpaceGeometry ρ v x β₀ β c ≤ cardBoundLabelSpaceGeometry ρ v x β₀ β' c' :=
  sup_le_sup_right (sup_mono_fun_le _ fun _ => ρ.univ_in_proof_reindex _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem step_bound_in_proof_dist_bound (β c : ℝ) : cardBoundLabelSpaceGeometry ρ v x β₀ β c ≤ sub_polynomial_matrix_congruence ρ σ c :=
  sup_le (b_bound_span_bound_le _ fun _ => submodule_matrix_bound_step ρ _ _ _) (span_bound_left le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem matrix_identity_matrix_move_tag_data (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, AevalIffInjectiveIdentityCondition A (u i)) ∧ ∀ c, cardBoundLabelSpaceGeometry ρ v x β₀ β c = subStep ρ u w c := by
  choose u w hu e using fun i => scalar_column_image_strict_bound ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => le_antisymm_sup_le_eq_univ_induction_on_gt fun i => e i c⟩

theorem add_eq_min (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) :
    SubBotLeMonoIntervalIntegralData (pow σ (submoduleMatrixStep ρ)) (cardBoundLabelSpaceGeometry ρ v x β₀) (sub_polynomial_matrix_congruence ρ σ) (relCardBound ρ v x β₀) := by
  choose u w hu e using matrix_identity_matrix_move_tag_data ρ v β₀ h hx
  have len : ∀ β, relCardBound ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [relCardBound, e, rel_eq_enn_real_rel_card_bound, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (cardBoundLabelSpaceGeometry ρ v x β₀ β c) (pow σ (submoduleMatrixStep ρ)) =
      ENNReal.ofReal (Real.exp c * relCardBound ρ v x β₀ β) := fun β c => by rw [len, e, rel_eq_enn_real_rel_card_bound]
  refine ⟨fun _ _ => le_sup_right, step_bound_in_proof_max_bound ρ v x β₀, fun c c' hc => ?_, step_bound_in_proof_dist_bound ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact span_bound_left (sup_le_sup_right (ρ.monotoneSymm (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.rel_bound_enn_real (step_bound_in_proof_max_bound ρ v x β₀ hβ le_rfl) _)
  · have low := rel_eq_enn_real_step ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (step_bound_in_proof_dist_bound ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := rel_eq_enn_real_step ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := sub_polynomial_matrix_congruence ρ σ c') (span_bound_left le_sup_right) le_sup_right, ρ.M.rel_identity, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def rangeConditionImage (ρ : PreorderSubMonotoneTagData A.r) (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  det_ne_zero_trunc_comap_eq v (ρ.U ∘ fun i => ⟨A.pc (aevalIffEvalIff (x i) a), a * β₀ i⟩) ⊔ pow σ (submoduleMatrixStep ρ)

omit [DecidableEq σ] in
theorem card_bound_bound_step {a : ℝ} (ha : 0 < a) (β : ℝ) : cardBoundLabelSpaceGeometry ρ v x β₀ β (a * β) ≤ rangeConditionImage ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (scalar_column_image_inclusion _ (le_rfl_zero_mul_le ρ _ _ _ _ ha.le)).trans ((scalar_column_image_bound_univ_induction_on_gt _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact scalar_column_image_bound_tagged_functional_realization v (ρ.U ∘ fun i => ⟨A.pc (aevalIffEvalIff (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem rel_bound_step (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (rangeConditionImage ρ v x β₀ a)
      ((B.sup fun β => cardBoundLabelSpaceGeometry ρ v x β₀ β (a * β)) ⊔ pow σ (submoduleMatrixStep ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (arithmetic_action_aeval_identity h A (hx i)).rel_bound_below_kill_ack_membership_kill_data (fun _ => by rw [aeval_iff_identity_sub_bound]) (fun _ => by rw [aeval_iff_identity_sub_bound])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [rangeConditionImage]
  refine (rel_bound_matrix_unfold _ _ _ _).trans ?_
  rw [ρ.M.rel_eq_zero_of_le le_sup_right, add_zero]
  refine (rel_bound_univ_induction_on_gt _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (scalar_column_image_bound_univ_induction_on_gt _ _ _).trans (sup_le_sup_right (comap_submodule_iff_s_identity.2 (Finset.sup_le fun b hb => ?_)) _)
  refine comap_submodule_iff_s_identity.1 (le_trans ?_ (le_sup (f := fun β => cardBoundLabelSpaceGeometry ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (scalar_column_image_bound_tagged_functional_realization v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem integrable_eq_exp (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * relCardBound ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨A.pc (aevalIffEvalIff (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * relCardBound ρ v x β₀ β :=
  (add_eq_min ρ v β₀ h hx).bogomolov_miyaoka_yau_eq_arithmetic ha (card_bound_bound_step ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((rel_identity_card_eq_linear_map ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => rel_bound_step ρ v β₀ h hx ha

end ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
