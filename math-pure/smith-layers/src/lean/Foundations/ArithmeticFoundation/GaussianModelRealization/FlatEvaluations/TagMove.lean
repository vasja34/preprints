-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.Local
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.HyperfilterLeAtTopFinSumFinEquiv
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.EqvEvalIff
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MoveComapSubmodule
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.FlatEvaluationComparison

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

private theorem at_top_in_proof_tag_move {ι : Type} [Finite ι] {x : ι → PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsNonnegativeFiltration) :
    ∀ᶠ I in atTop, ∀ i, TagCondition I (x i) :=
  eventually_all.2 fun i => let ⟨J, hJImpl⟩ := (hx i).1
    (eventually_ge_atTop J).mono fun _ hI => TagCondition.mono ⟨hx i, hJImpl⟩ hI

variable {F : Flat} {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : TagMatrixConditionUltrafilterRec F r)
include h

theorem TagMatrixConditionUltrafilterRec.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (SampleSpace BinaryIndex)) (hb : ∀ k, (b k).c.IsNonnegativeFiltration) (ha : ∀ i, (a i).c.IsNonnegativeFiltration)
    (hg : IsRenaming g) :
    r.N (Tag.map (PartitionPath.move g) ∘ b) (Tag.map (PartitionPath.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, hJImpl⟩ := hg
  obtain ⟨I, hI, hb, ha⟩ := ((eventually_ge_atTop J).and ((at_top_in_proof_tag_move hb).and (at_top_in_proof_tag_move ha))).exists
  have hg := renaming_in_proof hJImpl hI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hb k).move hg) fun i => (ha i).move hg)
    ((h I b a m hb ha).congr fun j => ?_))
  obtain ⟨e, he⟩ := elim_inr_iff_lab hg j
  refine Eq.trans ?_ (comap_submodule_identity_planar_tensor_families F e ..)
  exact le_antisymm
    ((matrix_comap_submodule (fun _ => (ImageUnivEquivFactorsThroughTheory.move_comap_submodule he _).2.up le_rfl) (fun _ => (ImageUnivEquivFactorsThroughTheory.move_comap_submodule he _).2.up le_rfl) m).sum_le_card F
      one_pos)
    ((matrix_comap_submodule (fun _ => (ImageUnivEquivFactorsThroughTheory.move_comap_submodule he _).1.up le_rfl) (fun _ => (ImageUnivEquivFactorsThroughTheory.move_comap_submodule he _).1.up le_rfl) m).sum_le_card F
      one_pos)

private theorem TagMatrixConditionUltrafilterRec.ack_membership_pos {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (y : ℝ≥0) (β : ℝ) :
    0 < r.ackMembership ⟨PartitionPath.zero, 0⟩ ⟨aevalIffEvalIff x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.differential_eq_aeval_aeval I (fun _ => x) (fun _ => hx.1) hx.value_nonneg_matrix
  have h₁ := hN (fun _ : Unit => (true, 0, 0)) (fun _ : Unit => (true, y, β)) 1
  have h₂ := hr'.matrixTagMatrixIccData.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩) (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  have h₃ := hr'.pair ((y : ℝ) • ξ true) (((0 : ℝ≥0) : ℝ) • ξ true)
  have h₀ : aevalIffEvalIff x ((0 : ℝ≥0) : ℝ) = PartitionPath.zero := ite_eq_left le_rfl
  simp only [Function.comp_def, Tag.up, zero_add] at h₂
  rw [PreorderMatrixColTagData.ackMembership, ← h₀, h₁, h₂]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_eq h₃.symm)

private theorem TagMatrixConditionUltrafilterRec.aeval_iff_pos {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    {s : FilteredColumnSystem BinaryIndex ρ κ} {I : Finset BinaryIndex} (hs : s.IsAdmissible (TagCondition I)) {a : ℝ} (ha : 0 ≤ a) : 0 < aevalIffGaussianModels r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  let v : Matrix ρ κ ℚ := s.v.map (↑)
  have e : (1 : Matrix Unit Unit ℚ) = (p * v : Matrix Unit κ ℚ) * q := by
    ext
    simp [p, q, v, Matrix.mul_apply, hi]
  refine (h.ack_membership_pos (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [PreorderMatrixColTagData.ackMembership, e]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨aevalIffEvalIff (s.x i) a, a * s.β i⟩) _ _ q fun i' _ hq => ?_).trans
    (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  obtain rfl : i' = i := (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem TagMatrixConditionUltrafilterRec.tendsto_gt_elim_distinct (hF : F.IsPositivelyHomogeneous) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (hs : s.IsAdmissible (LocalImpl I E)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun j => (polynomialGNonneg F.toTensorValuation (inlInrLocal E j L)).sSupGNonnegSSup (tendstoGtElimDistinct s I E j) (inlLocal s I E j) - L * submoduleRatFunc I j) elimDistinct
      (𝓝 (L * Real.log (aevalIffGaussianModels r s (1 / L)))) := by
  have hon (i) : TagCondition I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.aeval_iff_pos ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (ImageUnivEquivFactorsThroughTheory.adjoinIdentityCMFieldProperties s I j L fun i => singleIdentityUltrafilterRec (s.x i)).ex F L) elimDistinct (𝓝 (aevalIffGaussianModels r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨PartitionPath.zero, 0⟩) (fun i => ⟨aevalIffEvalIff (s.x i) (1 / L), 1 / L * s.β i⟩) _ (fun _ => aeval_iff_value_nonneg I)
      fun i => (hon i).aeval_iff_eval_iff _).congr fun j => (ImageUnivEquivFactorsThroughTheory.single_identity_eq_adjoin_identity I j F hL hF fun i => (hon i).1.1).symm
  have hR : Tendsto (fun j => (∑ e ∈ E, e) * derivMemW j) elimDistinct (𝓝 0) := by
    simpa using (FlatRecTheory.tendsto_at_top_tag_condition.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have hupImpl := hP.mul ((hR.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at hupImpl
  have hW : Tendsto (fun j => (ImageUnivEquivFactorsThroughTheory.inlInrInl s I E j L).ex F L) elimDistinct (𝓝 (aevalIffGaussianModels r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP hupImpl (fun j => ImageUnivEquivFactorsThroughTheory.single_identity_bound_flat_evaluation_comparison I j F hL fun i => (hs.1 i).2.2)
      fun j => ImageUnivEquivFactorsThroughTheory.single_identity_bound I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (FlatRecTheory.value_pos_tag_condition j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he) (FlatRecTheory.value_pos_tag_condition j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [KroneckerMapTraceEnd.exp_identity_exp_mul_refl_trans_gen F L fun h0 => hj.ne' (KroneckerMapTraceEnd.value_eq_zero_exp_mul_refl_trans_gen F L h0), Real.log_exp, mul_div_cancel₀ _ hL.ne']
  rfl

end ArithmeticProofFramework.FlatRealization
