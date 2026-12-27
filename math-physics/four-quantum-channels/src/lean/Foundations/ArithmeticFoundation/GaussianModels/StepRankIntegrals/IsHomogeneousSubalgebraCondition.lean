-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.TendstoGtDist
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.MatrixEqInl
import ArithmeticFoundation.GaussianModels.CentralLimitModels.ExistsSubmoduleEval
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.TendstoGtStep

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.CongrDistLimUnderTheory
open RadialMetricAction PartitionPath RealValuedLattice

variable {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}

theorem aeval_iff_identity_is_homogeneous_subalgebra_condition (k : ℕ) : (zero : PartitionPath MixedAlphabetIndex).pull k = zero := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, zero, F, ht, ite_true]
  · simp only [pull, zero, F, ht, ite_false, ite_self]
    rfl

theorem pull_in_proof_is_homogeneous_subalgebra_condition (hx : x.IsNonnegativeFiltration) (k : ℕ) : (x.pull k).IsNonnegativeFiltration := let ⟨_, h⟩ := hx.1; (pull_submodule_card k hx h).1

theorem le_total_imp (h : x.IsFiltrationOn I) : OnCommonChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem tendsto_gt_pull_step_rank_integrals (hx : x.IsNonnegativeFiltration) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (tendsto_gt_submodule_card hx hx (le_total_imp h)).sqrt
  simpa only [← h.norm_eq_valuation_bound, fun k => (pull_submodule_card k hx h).2.norm_eq_valuation_bound.symm, Real.sqrt_sq (PartitionPath.norm_nonneg_partition_path_norm _)] using lim

theorem sub_le_sum_is_homogeneous_subalgebra_condition {M : FiniteMassSubmoduleSystem.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |FiniteMassSubmoduleSystem.rank (columnSpan v U) - FiniteMassSubmoduleSystem.rank (columnSpan v V)| ≤ ∑ i, rankDistance (U i) (V i) := by
  have mulMemOfReal : ∀ U V : κ → M.Sub Unit, FiniteMassSubmoduleSystem.rank (columnSpan v U) - FiniteMassSubmoduleSystem.rank (columnSpan v V) ≤ ∑ i, rankDistance (U i) (V i) :=
    fun U V => (FromColsISupSumTheory.sub_le_rel v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [rank_distance_eq_rel_add_rel]; exact le_add_of_nonneg_right (rel_nonneg _ _))
  exact abs_sub_le_iff.2 ⟨mulMemOfReal U V, by simpa only [sup_comm_inf_comm_eq] using mulMemOfReal V U⟩

variable (m : GaussianSeedModel BinaryIndex)

def limitingFiltration (x : PartitionPath MixedAlphabetIndex) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_gt_pull (hx : x.IsNonnegativeFiltration) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limitingFiltration m x)) :=
  haveI := L2Filtration.complete_space (L := m.M.Sub Unit)
  (m.cauchy_seq_gt_pull hx).tendsto_limUnder

theorem aeval_iff_identity_step_rank_integrals : limitingFiltration m zero = m.F zero :=
  tendsto_nhds_unique (tendsto_gt_pull m le_top_imp_map.zero) (by simpa only [aeval_iff_identity_is_homogeneous_subalgebra_condition] using tendsto_const_nhds)

theorem step_eq_norm_is_homogeneous_subalgebra_condition (hx : x.IsNonnegativeFiltration) (ne : x ≠ zero) (b : ℝ) : val ((limitingFiltration m x).step b) = gaussianRealReal x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.norm_eq_zero_iff.1 e)
  refine L2Filtration.step_identity_tendsto_gt_step (L := m.M.Sub Unit) m.mass (tendsto_gt_pull m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (continuous_at_gt_tendsto_gt_at_top pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((continuous_at_gt_tendsto_gt_at_top pos c).tendsto.comp
    ((tendsto_gt_pull_step_rank_integrals hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.step_eq_norm le_top_imp_map m.uniform_mordell_count_sharp_iff_root (pull_in_proof_is_homogeneous_subalgebra_condition hx k) c).symm

structure IsHomogeneousSubalgebraCondition (y : ℕ → PartitionPath BinaryIndex) (x : PartitionPath MixedAlphabetIndex) : Prop where
  chain : x.IsNonnegativeFiltration
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (limitingFiltration m x))
  zero : x = zero → ∀ k, y k = zero

theorem pull_gt (hx : x.IsNonnegativeFiltration) : IsHomogeneousSubalgebraCondition m (fun k => x.pull k) x :=
  ⟨hx, tendsto_gt_pull m hx, fun e k => e ▸ aeval_iff_identity_is_homogeneous_subalgebra_condition k⟩

variable {m} in
theorem IsHomogeneousSubalgebraCondition.tendsto_gt_step_step_rank_integrals {y : ℕ → PartitionPath BinaryIndex} (h : IsHomogeneousSubalgebraCondition m y x) (b : ℝ) :
    Tendsto (fun k => rankDistance ((m.F (y k)).step b) ((limitingFiltration m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = PartitionPath.zero
  · simpa only [h.zero e, e, aeval_iff_identity_step_rank_integrals, value_eq_zero_directed_partial_sups] using tendsto_const_nhds
  refine L2Filtration.tendsto_gt_step_unit (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [step_eq_norm_is_homogeneous_subalgebra_condition m h.chain e]
  exact (continuous_at_gt_tendsto_gt_at_top (fun n => e (h.chain.1.norm_eq_zero_iff.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem equiv_gt_pull {κ : Type} [Finite κ] {x : κ → PartitionPath MixedAlphabetIndex} (hx : ∀ i, (x i).IsNonnegativeFiltration)
    {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : IsRenaming g) : ∃ h : ℕ → Equiv.Perm (SampleSpace BinaryIndex),
      (∀ k, IsRenaming (h k)) ∧ ∀ i, IsHomogeneousSubalgebraCondition m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := polynomial_ne_num x fun i => (hx i).1
  obtain ⟨h, supportEqAlgebraMap, lim⟩ := m.tendsto_gt_dist_step_rank_integrals (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => le_top_imp_map.move (hx i) ⟨I, hI⟩
  refine ⟨h, supportEqAlgebraMap, fun i => ⟨chain i, (tendsto_gt_pull m (chain i)).congr_dist
    (lim _ (hx i) ((on i).elim_condition_mono_finite Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = PartitionPath.zero := by
    rw [← (hx i).1.norm_eq_zero_iff, ← (hx i).1.move_eq_norm ⟨I, hI⟩, (chain i).1.norm_eq_zero_iff, e]
  rw [this, aeval_iff_identity_is_homogeneous_subalgebra_condition, aeval_iff_identity_value_nonneg]

theorem tendsto_gt_step_is_homogeneous_subalgebra_condition {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → PartitionPath MixedAlphabetIndex}
    {y : κ → ℕ → PartitionPath BinaryIndex} (h : ∀ i, IsHomogeneousSubalgebraCondition m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (limitingFiltration m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => sub_le_sum_is_homogeneous_subalgebra_condition v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_gt_step_step_rank_integrals (a i)

theorem move_step_rank {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath MixedAlphabetIndex) (a : κ → ℝ)
    (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (hx : ∀ i, (x i).IsNonnegativeFiltration) (hg : IsRenaming g) :
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (limitingFiltration m ((x i).move g)).step (a i)) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (limitingFiltration m (x i)).step (a i)) := by
  obtain ⟨h, supportEqAlgebraMap, approx⟩ := equiv_gt_pull m hx hg
  exact tendsto_nhds_unique ((tendsto_gt_step_is_homogeneous_subalgebra_condition m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => pull_in_proof_is_homogeneous_subalgebra_condition (hx i) k) (supportEqAlgebraMap k))
    (tendsto_gt_step_is_homogeneous_subalgebra_condition m v (fun i => pull_gt m (hx i)) a)

theorem tendsto_gt_is_homogeneous_subalgebra_condition {ι : Type} [Fintype ι] (w : SubmoduleEval ℚ ({x : PartitionPath MixedAlphabetIndex // x.IsNonnegativeFiltration} × ℝ) ι) :
    Tendsto (fun k => FiniteMassSubmoduleSystem.rank (M := m.M) (w.eval (subRepresentsColumnFunctional PartitionPath.IsNonnegativeFiltration fun x => m.F (x.pull k)))) atTop
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := m.M) (w.eval (subRepresentsColumnFunctional PartitionPath.IsNonnegativeFiltration (limitingFiltration m))))) := by
  obtain ⟨l, eval_bound_in_proof⟩ := w.exists_sub_general_position.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (sub_bound (L := m.M.Sub ι) _ _).trans (eval_bound_in_proof _ _ _)) ?_)
  simpa [subRepresentsColumnFunctional] using tendsto_list_sum l fun a _ => (pull_gt m a.1.2).tendsto_gt_step_step_rank_integrals a.2

theorem norm_identity_is_homogeneous_subalgebra_condition {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x x' : PartitionPath N}
    (hc : OnCommonChain I x x') : x.norm ^ 2 = entropyProfilePairing I x x ∧ x.norm * (entropyProfilePairing I x x' / x.norm) = entropyProfilePairing I x x' ∧
      (entropyProfilePairing I x x' / x.norm) ^ 2 + √(entropyProfilePairing I x' x' - (entropyProfilePairing I x x' / x.norm) ^ 2) ^ 2 = entropyProfilePairing I x' x' := by
  have root : √(entropyProfilePairing I x x) = x.norm := by rw [← hc.1.norm_eq_valuation_bound, Real.sqrt_sq x.norm_nonneg_partition_path_norm]
  exact root ▸ covariance_sqrt_factorization (hc.1.norm_eq_valuation_bound ▸ sq_nonneg _) (hc.2.1.norm_eq_valuation_bound ▸ sq_nonneg _) (entropy_pairing_sq_le hc.1 hc.2.1)

theorem tendsto_gt_pull_is_homogeneous_subalgebra_condition (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (hc : OnCommonChain I x x') :
    Tendsto (fun k => entropyProfilePairing (MixedAlphabetIndex.submodule_card_power_estimates k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (entropyProfilePairing I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(pull_in_proof_is_homogeneous_subalgebra_condition hx k).1.norm_eq_zero_iff, hx.1.norm_eq_zero_iff.1 e, aeval_iff_identity_is_homogeneous_subalgebra_condition]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (tendsto_gt_submodule_card hx hx' hc).div (tendsto_gt_pull_step_rank_integrals hx) e

theorem hx_law : HasGaussianChainLaw PartitionPath.IsNonnegativeFiltration (limitingFiltration m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, L2Filtration.jointRankMeasure (m.F (x.pull k)) (m.F (x'.pull k)) = measureTaggedFunctionalRealization _ _ _ := fun k =>
    have h := norm_identity_is_homogeneous_subalgebra_condition (submodule_card_pull k hx hx' hc)
    L2Filtration.measure_identity _ _ fun a b => (real_identity_measure_eq_prod _ _ _ a b).trans (m.normal _ _ _ (pull_in_proof_is_homogeneous_subalgebra_condition hx k)
      (pull_in_proof_is_homogeneous_subalgebra_condition hx' k) (submodule_card_pull k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := norm_identity_is_homogeneous_subalgebra_condition hc
  rw [← real_identity_measure_eq_prod, linear_combination_eq (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← FiniteMassSubmoduleSystem.sub_card_eq, ← L2Filtration.joint_rank_measure_ici_prod_ici]
  congr 1
  refine le_antisymm_cont_eq (l := atTop) (fun k => L2Filtration.jointRankMeasure (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := tendsto_gt_is_homogeneous_subalgebra_condition m ((SubmoduleEval.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [SubmoduleEval.eval, subRepresentsColumnFunctional] at word
    simp only [L2Filtration.joint_rank_measure_ici_prod_ici]
    exact word
  · have hHxIdentityIsHomogeneousSubalgebraCondition := tendsto_gt_pull_is_homogeneous_subalgebra_condition hx hx' hc
    simp only [law]
    exact tendsto_gt_at_top_step_rank_integrals (tendsto_gt_pull_step_rank_integrals hx) hHxIdentityIsHomogeneousSubalgebraCondition
      ((tendsto_gt_submodule_card hx' hx' (le_total_imp hc.2.1)).sub (hHxIdentityIsHomogeneousSubalgebraCondition.pow 2)).sqrt hf bound

theorem tendsto_nhds_unique_hx_eq (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (on : x.IsFiltrationOn I)
    (hcovInProof : x'.IsFiltrationOn I') (hd : Disjoint I I') : limitingFiltration m (x.add x') = limitingFiltration m x ⊞₂ limitingFiltration m x' := by
  refine tendsto_nhds_unique (tendsto_gt_pull m (le_top_imp_map.add hx hx' on hcovInProof hd))
    (((continuous_gt.tendsto _).comp ((tendsto_gt_pull m hx).prodMk_nhds (tendsto_gt_pull m hx'))).congr fun k => ?_)
  rw [pull_identity_tendsto_gt_dist]
  exact (m.add _ _ _ _ (pull_in_proof_is_homogeneous_subalgebra_condition hx k) (pull_in_proof_is_homogeneous_subalgebra_condition hx' k) (pull_submodule_card k hx on).2 (pull_submodule_card k hx' hcovInProof).2
    (disjoint_submodule_card k hd k)).symm

theorem step_pull : IndependentRanksMultiply PartitionPath.IsNonnegativeFiltration (limitingFiltration m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_submodule_eval hS
  obtain ⟨w', rfl, hcovInProof⟩ := exists_submodule_eval hT
  obtain ⟨v, hvImpl⟩ := w.sub_eq_eval w'
  have step : ∀ k {A : Finset MixedAlphabetIndex} (x : PartitionPath MixedAlphabetIndex) (a : ℝ), x.IsNonnegativeFiltration → x.IsFiltrationOn A →
      (m.F (x.pull k)).step a ∈ stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F (MixedAlphabetIndex.submodule_card_power_estimates k A) :=
    fun k _ x a hx hA => ⟨_, a, pull_in_proof_is_homogeneous_subalgebra_condition hx k, (pull_submodule_card k hx hA).2, rfl⟩
  have lim := tendsto_gt_is_homogeneous_subalgebra_condition m v
  rw [hvImpl m.M.toSubmoduleSystem] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((tendsto_gt_is_homogeneous_subalgebra_condition m w).mul (tendsto_gt_is_homogeneous_subalgebra_condition m w'))
  rw [hvImpl m.M.toSubmoduleSystem]
  exact m.prod _ _ (disjoint_submodule_card k hd k) _ _ (on _ _ _ (step k)) (hcovInProof _ _ _ (step k))

end ArithmeticProofFramework.CongrDistLimUnderTheory
