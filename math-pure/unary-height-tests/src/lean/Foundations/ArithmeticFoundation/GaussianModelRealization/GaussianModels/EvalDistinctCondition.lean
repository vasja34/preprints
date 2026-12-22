-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.ComapSubmodule
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.TagLeSupOfLeLeft
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GramRead

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

variable {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} (F : InjectiveIdentityMatrixAgreeTagData r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def PullAddSubmonoidCondition (u : F.C) : Prop := u = F.pc PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBoundAevalIff I x ∧ u = F.injectiveIdentity x b
def AevalIffCondition (τ : F.R) : Prop := τ = F.pr PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBoundAevalIff I x ∧ τ = F.sτ x b

theorem filter_le_mul_eval_distinct_condition (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 fun _ => F.pc PartitionPath.zero) (1 : Matrix μ μ ℚ) : ℝ) =
      Fintype.card μ := by
  have h := F.extend_cond_eq_exp (ρ := μ) (Empty.elim : Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.reindex_impl _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h

theorem extend_cond_eq_exp [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, PullAddSubmonoidCondition F (a i)) (v : Matrix μ ι ℚ) :
    ElimMatrixConditionGaussianModels F.r (F.pc PartitionPath.zero) (F.pr PartitionPath.zero) a v := fun c hc => F.extend_cond_eq_exp a v c hc ha

theorem aeval_iff_eval_distinct_condition [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, AevalIffCondition F (b k)) (v : Matrix κ μ ℚ) :
    ElimMatrixConditionTagLeSupOfLeLeft F.r (F.pc PartitionPath.zero) (F.pr PartitionPath.zero) b v := fun c hc => F.aeval_iff_eval_distinct_condition b v c hc hb

structure RankMatrixCondition {C R : Type} (r : CardMonoCondition C R) (traceEqZero : F.C → C) (fr : F.R → R) : Prop where
  matrixTagMatrixIccData : r.LocSubmoduleConditionScalarSubmoduleMaps
  powIdentityEvaluationOfTags : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C) (m : Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map traceEqZero ∘ a) m = F.r.N b a m
  inr_extend_cond_target : ∀ u, PullAddSubmonoidCondition F u → r.TagMatrixCondition (traceEqZero u) (traceEqZero (F.pc PartitionPath.zero))
  inr_extend_cond : ∀ τ, AevalIffCondition F τ → r.TagMatrixConditionTagPreorder (fr τ) (fr (F.pr PartitionPath.zero))

variable {F} {C R : Type} {r : CardMonoCondition C R} {traceEqZero : F.C → C} {fr : F.R → R} {ρ : PreorderSubMonotoneTagData r}

def EvalDistinctCondition (traceEqZero : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : AddMonoidAlgebraCondition ρ c₀ t₀) (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, PullAddSubmonoidCondition F u ∧ AevalIffCondition F τ ∧ U = evalDistinct W (traceEqZero u) ∧ U = cardEqLinearMap W (fr τ)

theorem unfold_eq_in_proof_eval_distinct_condition (b : ℝ) : gaussianRealRealTaggedFunctionalRealization 0 b = 0 ∨ gaussianRealRealTaggedFunctionalRealization 0 b = 1 := by
  unfold gaussianRealRealTaggedFunctionalRealization
  by_cases hb : b ≤ 0
  · right; simp [hb]
  · left; simp [hb]

namespace RankMatrixCondition
variable (E : RankMatrixCondition F r traceEqZero fr) (W : AddMonoidAlgebraCondition ρ (traceEqZero (F.pc PartitionPath.zero)) (fr (F.pr PartitionPath.zero)))
include E

theorem ack_membership_eq_exp (b : Tag F.R) (a : Tag F.C) : r.ackMembership (b.map fr) (a.map traceEqZero) = F.r.ackMembership b a :=
  congrArg NNReal.toReal (E.powIdentityEvaluationOfTags (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem eval_distinct_sub_membership {a : ι → F.C} (ha : ∀ i, PullAddSubmonoidCondition F (a i)) (q : Matrix μ ι ℚ) :
    FiniteMassSubmoduleSystem.rank (M := W.N) (det_ne_zero_trunc_comap_eq q fun i => evalDistinct W (traceEqZero (a i))) = F.r.N (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 a) q := by
  rw [TagReadTheory.eval_distinct_sub_membership (fun i => E.inr_extend_cond_target _ (ha i)), ← E.powIdentityEvaluationOfTags]
  rfl

theorem sub_membership_matrix [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, AevalIffCondition F (b k)) (p : Matrix κ μ ℚ) :
    FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (fr (b k))) =
      Fintype.card μ - F.r.N (subMembership 0 b) (subMembership 0 fun _ => F.pc PartitionPath.zero) p := by
  rw [TagReadTheory.sub_membership_matrix (fun k => E.inr_extend_cond _ (hb k)), ← filter_le_mul_eval_distinct_condition F μ, ← E.powIdentityEvaluationOfTags, ← E.powIdentityEvaluationOfTags]
  rfl

theorem sub_eq_card : FiniteMassSubmoduleSystem.rank (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.sub_membership_matrix W (μ := Unit) (b := (Empty.elim : Empty → F.R)) (fun k => k.elim) 0
  simpa [top_identity_comap_submodule_eq_direct_sum, F.r.zero] using h

theorem arithmetic_action_aeval_identity (h : MatrixMoveTagData r₀) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition r (fun (_ : Bool) y => traceEqZero (F.pc (aevalIffEvalIff x y))) (fun _ y => fr (F.pr (aevalIffEvalIff x y)))
      fun _ _ => PartitionPath.entropyProfilePairing I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.value_nonneg_matrix
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.aeval_iff_eval_iff _) fun _ => hx.aeval_iff_eval_iff _, ← E.powIdentityEvaluationOfTags]
  rfl

theorem read_gt_eval_distinct_condition (h : MatrixMoveTagData r₀) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (b : ℝ) :
    EvalDistinctCondition traceEqZero fr W (W.read Unit (ρ.aevalEqRange ⟨fr (F.pr PartitionPath.zero), 0⟩ (fun y => traceEqZero (F.pc (aevalIffEvalIff x y))) 0 b)) := by
  have h0 : aevalIffEvalIff x 0 = PartitionPath.zero := ite_eq_left le_rfl
  have hF := E.arithmetic_action_aeval_identity h hx
  have hc : ∀ _ : Bool, traceEqZero (F.pc (aevalIffEvalIff x 0)) = traceEqZero (F.pc PartitionPath.zero) := fun _ => by rw [h0]
  have hr : ∀ _ : Bool, fr (F.pr (aevalIffEvalIff x 0)) = fr (F.pr PartitionPath.zero) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (PartitionPath.entropyProfilePairing I x x)).eq_or_lt with hσ | hσ
  · have hb := le_sup_right_le_rfl_le ρ ⟨fr (F.pr PartitionPath.zero), 0⟩ (fun y => traceEqZero (F.pc (aevalIffEvalIff x y))) 0 b
    rw [h0] at hb
    have hl := read_eq_rel_card_eq_linear_map W le_sup_right ((n_identity _).le.trans hb.1) (hb.2.trans (n_identity _).ge)
    rw [n_identity, hF.rel_eq_enn_real_aeval_eq_range hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases unfold_eq_in_proof_eval_distinct_condition b with e | e <;> rw [e] at hl
    · exact .inl (FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge bot_le (by simp [hl, FiniteMassSubmoduleSystem.rank_bot])).symm
    · exact .inr (.inl (FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge le_top (by simp [hl, E.sub_eq_card W])))
  · have hu : PullAddSubmonoidCondition F (F.injectiveIdentity x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ : AevalIffCondition F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.sup_le_below_eq hc hr ρ E.matrixTagMatrixIccData true (Real.sqrt_pos.1 hσ)
        ⟨E.inr_extend_cond_target _ hu, fun y hy => (E.ack_membership_eq_exp ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.ack_membership_eq_exp ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.above_below_eq hc hr ρ E.matrixTagMatrixIccData true (Real.sqrt_pos.1 hσ)
        ⟨E.inr_extend_cond _ hτ, fun y hy => (E.ack_membership_eq_exp ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.ack_membership_eq_exp ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end RankMatrixCondition

variable {W : AddMonoidAlgebraCondition ρ (traceEqZero (F.pc PartitionPath.zero)) (fr (F.pr PartitionPath.zero))}

theorem matrix_eq_eval_distinct_eval_distinct_condition {U : ι → W.N.Sub Unit} (hU : ∀ i, EvalDistinctCondition traceEqZero fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, PullAddSubmonoidCondition F (a i)) ∧ det_ne_zero_trunc_comap_eq q U = det_ne_zero_trunc_comap_eq q' fun i => evalDistinct W (traceEqZero (a i)) := by
  have : ∀ i, ∃ (u : F.C) (v : μ → ℚ), PullAddSubmonoidCondition F u ∧ columnImage (fun m => q m i) (U i) = columnImage v (evalDistinct W (traceEqZero u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (SubmoduleSystem.Sub.sub_eq_bot_submodule_system _).trans (le_bot_iff.1 (comap_submodule_iff_s_identity.2 (le_top.trans (comap_submodule_eq_top _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, eval_distinct_eq_top]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha hvImpl using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => hvImpl i⟩

theorem matrix_identity_eval_distinct_condition {K : κ → W.N.Sub Unit} (hK : ∀ k, EvalDistinctCondition traceEqZero fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, AevalIffCondition F (b k)) ∧ mvPolynomialIffEval p K = mvPolynomialIffEval p' fun k => cardEqLinearMap W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), AevalIffCondition F τ ∧
      (K k).comap (fun _ m => p k m) = (cardEqLinearMap W (fr τ)).comap fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, bot_identity_card_eq_linear_map]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (comap_top_subspace _).trans (comap_submodule_eq_top _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb hvImpl using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => hvImpl k⟩

end ArithmeticProofFramework.FlatRealization.TagReadTheory
