-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.AevalIff
import ArithmeticFoundation.GaussianModelRealization.GaussianModels.TagMove
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.MatrixIdentity
import ArithmeticFoundation.GaussianModelRealization.GaussianModels.UnivInductionOnGt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open RadialMetricAction
variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem aeval_iff_value_nonneg (I : Finset BinaryIndex) : TagCondition I PartitionPath.zero := TagDensLeOneTheory.aeval_iff_value_nonneg I
theorem TagCondition.aeval_iff_eval_iff {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) (y : ℝ) : TagCondition I (aevalIffEvalIff x y) := TagDensLeOneTheory.unfold_exacts_value_nonneg h y
theorem TagCondition.add {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} (h : TagCondition I x) (h' : TagCondition I' x') : TagCondition (I ∪ I') (x.add x') :=
  TagDensLeOneTheory.neg_pos_subset_union_left h h'
theorem TagCondition.mono {I J : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) (hJImpl : I ⊆ J) : TagCondition J x := TagDensLeOneTheory.elim_condition_mono_finite_value_nonneg h hJImpl
theorem TagCondition.move {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) :
    TagCondition I (x.move g) := TagDensLeOneTheory.move_in_proof_value_nonneg h hg
theorem aeval_iff_eq_x (x : PartitionPath BinaryIndex) : x.add PartitionPath.zero = x ∧ PartitionPath.zero.add x = x := TagDensLeOneTheory.aeval_iff_identity_gaussian_models x
theorem unfold_eval_iff_eq (x x' : PartitionPath BinaryIndex) (y : ℝ) : aevalIffEvalIff (x.add x') y = (aevalIffEvalIff x y).add (aevalIffEvalIff x' y) := TagDensLeOneTheory.unfold_eval_iff_eq x x' y
theorem TagCondition.value_nonneg_matrix {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) : PartitionPath.OnCommonChain I x x := TagDensLeOneTheory.le_total_imp h.2
theorem value_nonneg_value_eq_zero (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : 0 ≤ PartitionPath.entropyProfilePairing I x x :=
  TagDensLeOneTheory.value_nonneg_value_eq_zero I x

namespace MatrixMoveTagData
variable (h : MatrixMoveTagData r) (ρ : PreorderSubMonotoneTagData r)
include h

private theorem derivative_eq_hahn_series {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition r (fun _ : Bool => aevalIffEvalIff x) (fun _ => aevalIffEvalIff x) fun _ _ => PartitionPath.entropyProfilePairing I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.value_nonneg_matrix

theorem le_sup_right_aeval_iff : Nonempty (AevalIffStepReadTagData ρ) := by
  classical
  obtain ⟨W⟩ := prime_le_icc ρ.M _ _ le_sup_right
    ((TagDensLeOneTheory.rel_eq_one (h.derivative_eq_hahn_series (aeval_iff_value_nonneg ∅)) (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _) (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have step_in_proof_l2_filtration : ∀ x : PartitionPath BinaryIndex, x.IsNonnegativeFiltration → IsL2Filtration fun b => W.read Unit (subAevalIff ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    TagDensLeOneTheory.read_gt_matrix_identity (h.derivative_eq_hahn_series ⟨hx, on⟩) (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _) (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _) W true
  exact ⟨⟨W, fun x => if hx : x.IsNonnegativeFiltration then .ofIsL2Filtration _ (step_in_proof_l2_filtration x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : AevalIffStepReadTagData ρ)

theorem mass_eq : m.W.N.mass = 1 :=
  TagDensLeOneTheory.sub_eq_one_matrix_identity (h.derivative_eq_hahn_series (aeval_iff_value_nonneg ∅)) (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _) (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _) m.W true

theorem move_eq_step {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → PartitionPath BinaryIndex) (a : κ → ℝ)
    (g : Equiv.Perm (SampleSpace BinaryIndex)) (hx : ∀ i, (x i).IsNonnegativeFiltration) (hg : IsRenaming g) :
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F ((x i).move g)).step (a i)) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (x i)).step (a i)) := by
  have existsMatrixFull : ∀ i, ((x i).move g).IsNonnegativeFiltration := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((TagCondition.mono ⟨hx i, on⟩ subset_union_left).move (ElimCondition.renaming_in_proof hg subset_union_right)).1
  have read : ∀ y : κ → PartitionPath BinaryIndex, (∀ i, (y i).IsNonnegativeFiltration) → FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact BotSupEqIntegrableOnExpMulIicTheory.read_eq_rel_univ_induction_on_gt m.W le_sup_right v (fun i => TagDensLeOneTheory.trace_eq_zero_matrix_identity ρ _ _ _ _)
        fun i => TagDensLeOneTheory.le_rfl_zero_mul_le ρ _ (TagDensLeOneTheory.aeval_iff_identity_sub_bound _) _ _
  rw [read _ existsMatrixFull, read x hx, TagDensLeOneTheory.rel_identity_tag_move h ρ _ hx a hg]

theorem sub_eq_submodule_system : HasGaussianChainLaw PartitionPath.IsNonnegativeFiltration m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact TagDensLeOneTheory.read_read_identity (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _)
    (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (hI : x.IsFiltrationOn I)
    (hI' : x'.IsFiltrationOn I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (TagCondition.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = PartitionPath.entropyProfilePairing I x x := ⟨_, Real.sq_sqrt (value_nonneg_value_eq_zero I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = PartitionPath.entropyProfilePairing I' x' x' := ⟨_, Real.sq_sqrt (value_nonneg_value_eq_zero I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @TagDensLeOneTheory.matrix_identity_step _ _ _ _ _ _ _ _ _ _ frame (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _) (fun _ => TagDensLeOneTheory.aeval_iff_identity_sub_bound _) m.W
  have matrixLog : conePairing (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have hMatrixEqPowGramRead : conePairing (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have hMatrixIdentityGramRead : conePairing (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : conePairing (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have hMatrixEqPowGaussianModels : conePairing (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have zzImpl : conePairing (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : radius (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [pow_eq_matrix, ← matrix_eq_pow, ← matrix_eq_pow, matrixLog, hMatrixEqPowGramRead, hMatrixIdentityGramRead, mul_zero, add_zero]
  refine w_identity ?_ ?_
  · rw [← sq_le_sq₀ (value_nonneg _) (value_nonneg _), norm, ← matrix_eq_pow, zzImpl]
  · rw [norm, matrix_identity, xz, matrix_identity, hMatrixEqPowGaussianModels]

end MatrixMoveTagData
end ArithmeticProofFramework.FlatRealization
