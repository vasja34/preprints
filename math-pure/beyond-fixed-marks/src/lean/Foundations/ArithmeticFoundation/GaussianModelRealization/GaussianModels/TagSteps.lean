-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.Step

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} {A : InjectiveIdentityMatrixAgreeTagData r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

def tagEvaluationOfTags {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_identity_tag_steps (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData A.r) (v : Matrix σ ι ℚ) {x : ι → PartitionPath BinaryIndex} (hx : ∀ i, TagCondition I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((det_ne_zero_trunc_comap_eq v fun i => step1Impl ρ' (x i) 0 (b i)) ⊔ pow σ (submoduleMatrixStep ρ')) (pow σ (submoduleMatrixStep ρ')) =
      ρ.M.rel ((det_ne_zero_trunc_comap_eq v fun i => subAevalIff ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zero, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zero, 0⟩)) := by
  let val : Tag {y // TagCondition I y} →o Tag (PartitionPath BinaryIndex) := tagEvaluationOfTags Subtype.val
  let ρ₀ := ρ.pull val val
  let ρ₁ := ρ'.pull (tagEvaluationOfTags fun y : {y // TagCondition I y} => A.pc y) (tagEvaluationOfTags fun y : {y // TagCondition I y} => A.pr y)
  let k₀ : Tag {y // TagCondition I y} := ⟨⟨PartitionPath.zero, aeval_iff_value_nonneg I⟩, 0⟩
  have steps := univ_induction_on_gt v fun i => ρ₀.read_gt ρ₁ k₀ (fun y => ⟨aevalIffEvalIff (x i) y, (hx i).aeval_iff_eval_iff y⟩) 0 (b i)
  have := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.ideal_identity_reindex (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m (fun k => (b k).c.2)
    fun i => (a i).c.2).trans (one_mul _).symm) steps (basic_empty_gt k₀)
  rw [ENNReal.coe_one, one_mul] at this
  exact this

theorem step_identity_tag_steps {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ) (ρ' : PreorderSubMonotoneTagData A.r) (v : Matrix σ ι ℤ) {x : ι → PartitionPath BinaryIndex}
    (hx : ∀ i, TagCondition I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (x i)).step (β - β₀ i)) = relCardBound ρ' (v.map (↑)) x β₀ β := by
  have up : ∀ i, subAevalIff ρ (x i) 0 (β - β₀ i) ≤ ρ.U ⟨PartitionPath.zero, 0⟩ ⊔ ρ.K ⟨PartitionPath.zero, 0⟩ := fun i => by
    simpa only [aeval_iff_identity_sub_bound] using zero_mul_sub_zero_le ρ ⟨PartitionPath.zero, 0⟩ (aevalIffEvalIff (x i)) 0 (β - β₀ i)
  rw [relCardBound, cardBoundLabelSpaceGeometry, rel_identity_tag_steps ρ ρ' _ hx, ← read_eq_rel_univ_induction_on_gt m.W le_sup_right v (fun i => trace_eq_zero_matrix_identity ρ _ _ _ _) up]
  simp only [fun i => m.step (x i) (hx i).1]

end ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
