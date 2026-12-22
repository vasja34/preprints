-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.ValueNonneg
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Reindex
import ArithmeticFoundation.GaussianModelRealization.GaussianModels.UnivInductionOnGt

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
open SubmoduleSystem.Sub

def tagEvaluationOfTags {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_identity_tag_move {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : MatrixMoveTagData r) (ρ : PreorderSubMonotoneTagData r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsNonnegativeFiltration) (b : ι → ℝ)
    {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : IsRenaming g) :
    ρ.M.rel ((det_ne_zero_trunc_comap_eq v fun i => subAevalIff ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zero, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zero, 0⟩)) =
      ρ.M.rel ((det_ne_zero_trunc_comap_eq v fun i => subAevalIff ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zero, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zero, 0⟩)) := by
  let val : Tag {y : PartitionPath BinaryIndex // y.IsNonnegativeFiltration} →o Tag (PartitionPath BinaryIndex) := tagEvaluationOfTags Subtype.val
  let existsMatrixFull : Tag {y : PartitionPath BinaryIndex // y.IsNonnegativeFiltration} →o Tag (PartitionPath BinaryIndex) := tagEvaluationOfTags fun y => y.1.move g
  let k₀ : Tag {y : PartitionPath BinaryIndex // y.IsNonnegativeFiltration} := ⟨⟨PartitionPath.zero, (aeval_iff_value_nonneg ∅).1⟩, 0⟩
  have steps := BotSupEqIntegrableOnExpMulIicTheory.univ_induction_on_gt v fun i => (ρ.pull val val).read_gt (ρ.pull existsMatrixFull existsMatrixFull) k₀
    (fun y => ⟨aevalIffEvalIff (x i) y, unfold_exacts (hx i) y⟩) 0 (b i)
  have statement_eq_proof_type := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.ideal_identity_reindex (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (BotSupEqIntegrableOnExpMulIicTheory.basic_empty_gt k₀)
  rw [ENNReal.coe_one, one_mul] at statement_eq_proof_type
  refine Eq.trans ?_ statement_eq_proof_type
  change _ = ρ.M.rel ((det_ne_zero_trunc_comap_eq v fun i => ρ.aevalEqRange ⟨PartitionPath.zero.move g, 0⟩ (fun y => (aevalIffEvalIff (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨PartitionPath.zero.move g, 0⟩)) (pow σ (ρ.K ⟨PartitionPath.zero.move g, 0⟩))
  simp only [aeval_iff_identity_value_nonneg, ← move_identity_value_nonneg]

end ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
