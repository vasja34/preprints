-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.TendstoBound
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.StatementEqProofType
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.HrWithLp

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open CastSuccLtLastIntegrableOnConstTheory

variable {F : Flat} {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : TagMatrixConditionUltrafilterRec F r)
include h

theorem TagMatrixConditionUltrafilterRec.differential_eq_aeval_aeval (I : Finset BinaryIndex) (x : Bool → PartitionPath BinaryIndex) (hx : ∀ j, (x j).IsNonnegativeFiltration)
    (hc : PartitionPath.OnCommonChain I (x false) (x true)) :
    EuclideanSpaceInnerCondition r (fun j => aevalIffEvalIff (x j)) (fun j => aevalIffEvalIff (x j)) fun j j' => PartitionPath.entropyProfilePairing I (x j) (x j') := by
  have hon : ∀ o, TagCondition I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : MatrixElimInrMonoAntitoneData I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.PrimesPminLogPminData (x o) (ξ o) := by
    obtain ⟨c, ξ, finiteIndexInProof, h₀, h₁⟩ := exists_matrix_range (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ finiteIndexInProof, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := tendsto_gt_log_statement_eq_proof_type c
  refine hr_with_lp F n c.e c.value_pos hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).valuation_bound_antitone_cast_succ (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨aevalIffEvalIff (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨aevalIffEvalIff (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).aeval_iff_eval_iff _) fun i => (hon _).aeval_iff_eval_iff _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have statement_eq_proof_type : ∀ o (y : ℝ≥0), ReadCondition (cMFieldPropertiesUltrafilterRec I j (aevalIffEvalIff (x o) y)) ((hend (n j) j ((y : ℝ) • ξ o)).comapSubmodule R.e) :=
    fun o y => R.statement_eq_proof_type ((hξ o).aeval_iff_eval_iff y.2) ((hon o).aeval_iff_eval_iff y).1.1
  exact (adjoin_identity_identity_comap_submodule F one_pos (fun k => (statement_eq_proof_type _ _).up _) (fun i => (statement_eq_proof_type _ _).up _) m).trans
    (comap_submodule_identity_planar_tensor_families F R.e 1 1 (fun k => (hend (n j) j _).up _) (fun i => (hend (n j) j _).up _) m)

theorem TagMatrixConditionUltrafilterRec.add (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : TagCondition I x) (hx' : TagCondition I' x') (hd : Disjoint I I') :
    EuclideanSpaceInnerCondition r (fun j => aevalIffEvalIff (![x, x', x.add x'] j)) (fun j => aevalIffEvalIff (![x, x', x.add x'] j))
      !![PartitionPath.entropyProfilePairing I x x, 0, PartitionPath.entropyProfilePairing I x x;
        0, PartitionPath.entropyProfilePairing I' x' x', PartitionPath.entropyProfilePairing I' x' x';
        PartitionPath.entropyProfilePairing I x x, PartitionPath.entropyProfilePairing I' x' x', PartitionPath.entropyProfilePairing I x x + PartitionPath.entropyProfilePairing I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := exists_matrix_range hx hx hx.value_nonneg_matrix
  obtain ⟨c', finiteIndexInProof, -, hAevalIffEval, -⟩ := exists_matrix_range hx' hx' hx'.value_nonneg_matrix
  obtain ⟨n, hR, hn⟩ := tendsto_gt_log_statement_eq_proof_type c
  obtain ⟨n', hR', hn'⟩ := tendsto_gt_log_statement_eq_proof_type c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → PartitionPath BinaryIndex × PartitionPath BinaryIndex := fun o y => (aevalIffEvalIff x (y * α o), aevalIffEvalIff x' (y * α' o))
  have hz : ∀ o y, TagCondition I (z o y).1 ∧ TagCondition I' (z o y).2 := fun o y => ⟨hx.aeval_iff_eval_iff _, hx'.aeval_iff_eval_iff _⟩
  have haddImpl : ∀ o y, (z o y).1.add (z o y).2 = aevalIffEvalIff (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : PartitionPath BinaryIndex, aevalIffEvalIff w 0 = PartitionPath.zero := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, aeval_iff_eq_x, unfold_eval_iff_eq]
  refine hr_with_lp F (fun j => linearIndependentIdentity (n j) (n' j)) (linearIndependentIdentity c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => linearIndependentIdentity (α o • ξ) (α' o • finiteIndexInProof)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [fin_sum_fin_equiv_eq_elim]
    exacts [c.value_pos p, c'.value_pos p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [fin_sum_fin_equiv_eq_elim]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [fin_sum_fin_equiv_eq_elim]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (hAevalIffEval.nonneg p)]
  · rw [sum_eq_fin_sum_fin_equiv, hξ.valuation_bound_antitone_cast_succ hξ hx hx, hAevalIffEval.valuation_bound_antitone_cast_succ hAevalIffEval hx' hx']
    simp only [fin_sum_fin_equiv_eq_elim, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨aevalIffEvalIff (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aevalIffEvalIff (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => haddImpl _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => haddImpl _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendsto_in_proof_hr_with_lp (by simpa only [haddImpl] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (at_top_in_proof_sign_identity_witt_vector_condition F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have statement_eq_proof_type : ∀ o (y : ℝ≥0), ∃ e, ReadCondition ((cMFieldPropertiesUltrafilterRec I j (z o y).1).mul (cMFieldPropertiesUltrafilterRec I' j (z o y).2)) e ∧
      ReadCondition e ((hend (linearIndependentIdentity (n j) (n' j)) j ((y : ℝ) • linearIndependentIdentity (α o • ξ) (α' o • finiteIndexInProof))).comapSubmodule
        ((R.e.prodCongr R'.e).trans (equivSumPiEquivProdPi (n j) (n' j)))) := fun o y => by
    rw [fin_sum_fin_equiv_surjective_eq, smul_smul, smul_smul]
    exact R.exists_comap_submodule_prod_congr R' (hξ.aeval_iff_eval_iff (mul_nonneg y.2 (hα o).1)) (hAevalIffEval.aeval_iff_eval_iff (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using statement_eq_proof_type
  exact ((adjoin_identity_identity_comap_submodule F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (adjoin_identity_identity_comap_submodule F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (comap_submodule_identity_planar_tensor_families F _ 1 1 (fun k => (hend _ j _).up _) (fun i => (hend _ j _).up _) m)

end ArithmeticProofFramework.FlatRealization
