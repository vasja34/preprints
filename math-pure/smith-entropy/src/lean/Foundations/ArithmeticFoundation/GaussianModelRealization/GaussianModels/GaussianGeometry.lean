-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import ArithmeticFoundation.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.Closed
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.AIdentity
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.TendstoFstNormal
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.DisjointEqMove
import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

structure GaussianGeometry (K : Type) [Field K] where
  M : FiniteMassSubmoduleSystem.{0} K
  mass : M.mass = 1
  F : PartitionPath MixedAlphabetIndex → M.F
  act : SubmoduleSystem.Action (renamingGroup MixedAlphabetIndex) M.toSubmoduleSystem
  rank_act : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((act.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S
  act_step_eq_step_move : ∀ (g : renamingGroup MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) a, x.IsFinitelySupportedFiltration → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : HasGaussianChainLaw PartitionPath.IsFinitelySupportedFiltration F
  normal : ∀ x x' : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → ∃ p q r, ∀ a b,
    FiniteMassSubmoduleSystem.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTail p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : PartitionPath MixedAlphabetIndex), ξ ≠ 0 → x.IsFinitelySupportedFiltration → F (x.dilate ξ) = ξ • F x
  add : ∀ I I' (x x' : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → x'.IsFiltrationOn I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x
  dist_lift : ∀ (ϱ : ℝ≥0) I (x x' : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → x'.IsFiltrationOn I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ), (∀ i j, (x i j).IsFiltrationOn (c.I j)) →
    FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
        ((F (PartitionPath.listSum (List.ofFn (x i)))).step (a i)))

namespace GaussianGeometry
variable {K : Type} [Field K] (A : GaussianGeometry K)
def actFiltration (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : A.M.F := FiniteMassSubmoduleSystem.mapFiltration (A.act.hom g) (A.rank_act g Unit) y
theorem step_eq_act (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) (a : ℝ) : (A.actFiltration g y).step a = (A.act.hom g).app Unit (y.step a) := rfl
theorem n_identity_gaussian_geometry (y : A.M.F) : A.actFiltration 1 y = y := L2Filtration.ext (funext fun _ => A.act.one Unit _)
theorem mul_identity_gaussian_geometry (g h : renamingGroup MixedAlphabetIndex) (y : A.M.F) : A.actFiltration (g * h) y = A.actFiltration g (A.actFiltration h y) :=
  L2Filtration.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (renamingGroup MixedAlphabetIndex) A.M.F where
  smul := A.actFiltration
  one_smul := A.n_identity_gaussian_geometry
  mul_smul := A.mul_identity_gaussian_geometry
theorem arithmetic_action_left_mul_matrix (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : g • y = A.actFiltration g y := rfl
theorem isometry_in_proof_gaussian_geometry (g : renamingGroup MixedAlphabetIndex) : Isometry (A.actFiltration g) := FiniteMassSubmoduleSystem.isometry_cone _ _
instance : IsIsometricSMul (renamingGroup MixedAlphabetIndex) A.M.F := ⟨A.isometry_in_proof_gaussian_geometry⟩
theorem move_identity (g : renamingGroup MixedAlphabetIndex) {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : A.actFiltration g (A.F x) = A.F (x.move g.1) :=
  L2Filtration.ext (funext fun a => A.act_step_eq_step_move g x a h)
theorem exists_filter (g : renamingGroup MixedAlphabetIndex) : A.actFiltration g 0 = 0 := FiniteMassSubmoduleSystem.cone_eq_zero _ _
theorem subgroup_equiv_nat_abs_eq_gaussian_geometry (g : renamingGroup MixedAlphabetIndex) (y z : A.M.F) : A.actFiltration g (y ⊞₂ z) = A.actFiltration g y ⊞₂ A.actFiltration g z :=
  FiniteMassSubmoduleSystem.cone_identity _ _ y z
theorem subgroup_equiv_nat_abs_eq (g : renamingGroup MixedAlphabetIndex) (ξ : ℝ≥0) (y : A.M.F) : A.actFiltration g (ξ • y) = ξ • A.actFiltration g y :=
  FiniteMassSubmoduleSystem.map_filtration_smul _ _ ξ y
theorem nat_abs_identity_gaussian_geometry (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) (c : ℝ) : A.actFiltration g (y.shift c) = (A.actFiltration g y).shift c := rfl
theorem subgroup_equiv_matrix_eq (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : (A.actFiltration g y).firstMoment = y.firstMoment := by
  rw [L2Filtration.firstMoment, actFiltration, FiniteMassSubmoduleSystem.cone_identity_filtration_isometry, L2Filtration.firstMoment]
theorem matrix_identity_renaming_group (g : renamingGroup MixedAlphabetIndex) (y z : A.M.F) : conePairing (A.actFiltration g y) (A.actFiltration g z) = conePairing y z := FiniteMassSubmoduleSystem.matrix_identity_filtration_isometry _ _ y z
def stepSubspaces : Set (A.M.Sub Unit) := {U | ∃ x a, PartitionPath.IsFinitelySupportedFiltration x ∧ U = (A.F x).step a}
def IsStepGenerated {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := SubmoduleSystem.GeneratedBy A.stepSubspaces ι S
theorem value_eq_zero_gaussian_geometry : A.F PartitionPath.zero = 0 := (HasGaussianChainLaw.algebra_map_map_ring_hom A.mass aeval_iff_imp_map A.chain).1
theorem sub_membership_gaussian_geometry : ⊤ ∈ A.stepSubspaces :=
  ⟨.zero, 0, aeval_iff_imp_map.zero, by rw [A.value_eq_zero_gaussian_geometry, L2Filtration.step_eq_bot, ite_eq_left le_rfl]⟩
theorem sub_membership_gaussian_models : ⊥ ∈ A.stepSubspaces :=
  ⟨.zero, 1, aeval_iff_imp_map.zero, by rw [A.value_eq_zero_gaussian_geometry, L2Filtration.step_eq_bot, ite_eq_right one_pos.not_ge]⟩
theorem IsStepGenerated.arithmetic_action_impl {A : GaussianGeometry K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.IsStepGenerated S) (g : renamingGroup MixedAlphabetIndex) :
    A.IsStepGenerated ((A.act.hom g).app ι S) :=
  (A.act.hom g).matrix_ne_nat_abs (𝒰 := A.stepSubspaces) (𝒱 := A.stepSubspaces)
    (fun _ ⟨x, a, hx, e⟩ => .gen ⟨_, a, hx.move g.2, e ▸ A.act_step_eq_step_move g x a hx⟩) h
theorem norm_identity {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : (A.F x).firstMoment = 0 ∧ radius (A.F x) = x.norm :=
  have facts := (HasGaussianChainLaw.algebra_map_map_ring_hom A.mass aeval_iff_imp_map A.chain).2.1 x h
  ⟨facts.1, facts.2.1⟩
theorem step_eq_norm {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) (b : ℝ) : FiniteMassSubmoduleSystem.rank ((A.F x).step b) = gaussianRealReal x.norm b :=
  ((HasGaussianChainLaw.algebra_map_map_ring_hom A.mass aeval_iff_imp_map A.chain).2.1 x h).2.2.1 b
theorem matrix_identity_gaussian_geometry {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : PartitionPath.OnCommonChain I x x') :
    conePairing (A.F x) (A.F x') = PartitionPath.entropyProfilePairing I x x' :=
  ((HasGaussianChainLaw.algebra_map_map_ring_hom A.mass aeval_iff_imp_map A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem matrix_eq_zero_gaussian_geometry {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : conePairing (A.F x) (A.F x') = 0 := by
  have sum := pow_eq_matrix (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd, (A.norm_identity ⟨_, h.add h' hd⟩).2, (A.norm_identity ⟨I, h⟩).2, (A.norm_identity ⟨I', h'⟩).2,
    PartitionPath.norm_identity_partition_path_norm h h' hd] at sum
  linarith
theorem valuation_bound_gaussian_geometry (I : Finset MixedAlphabetIndex) : L2Filtration.IsOpposite (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) := by
  have lift := A.lift 1 I _ (PartitionPath.submodule_condition_block_copies le_top)
  rw [NNReal.coe_one, PartitionPath.submodule_condition_eq_aeval_iff, A.value_eq_zero_gaussian_geometry, one_smul] at lift
  exact lift.symm
theorem valuation_bound_gaussian_models {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : L2Filtration.PairingsCancelOnSteps (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) (A.F (x.add x')) := by
  have top : (PartitionPath.F (coordinatePartition I)).IsFiltrationOn I := PartitionPath.zero_le_one_move le_rfl
  have top' : (PartitionPath.negativeStep ⊤ I).IsFiltrationOn I := PartitionPath.submodule_condition_block_copies le_top
  have chain := (h.lift_valuation_bound le_rfl le_rfl).2
  rw [h.valuation_eq_zero] at chain
  have par : IdealIndRenameBindData (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) (A.F x) := by
    rw [IdealIndRenameBindData, A.matrix_identity_gaussian_geometry chain.1, A.matrix_identity_gaussian_geometry chain.2, PartitionPath.valuation_bound_identity_ideal_ind_rename_bind_data I x (.negativeStep ⊤ I), PartitionPath.valuation_bound_identity_partition_paths h,
      PartitionPath.valuation_bound_identity_ideal_ind_rename_bind_data I x, add_neg_cancel]
  have par' : IdealIndRenameBindData (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) (A.F x') := by
    rw [IdealIndRenameBindData, A.matrix_eq_zero_gaussian_geometry h' top hd.symm, A.matrix_eq_zero_gaussian_geometry h' top' hd.symm, add_zero]
  rw [(A.valuation_bound_gaussian_geometry I).iff_step_add_comm, A.add I I' x x' h h' hd]
  exact par.box (A.valuation_bound_gaussian_geometry I) par'
private theorem pow_identity_gaussian_geometry {I : Finset MixedAlphabetIndex} {Y : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) : radius (A.F (PartitionPath.F Y)) ^ 2 = partitionEntropy I Y := by
  rw [(A.norm_identity ⟨I, PartitionPath.zero_le_one_move h⟩).2, (PartitionPath.zero_le_one_move h).norm_eq_valuation_bound, (PartitionPath.entropy_pairing_of_le h le_rfl).2]
private theorem dist_eq_sub_gaussian_geometry {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (le : Y ≤ Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = partitionEntropy I Y - partitionEntropy I Y' := by
  rw [integrable_on_eq_ioi, A.pow_identity_gaussian_geometry h, A.pow_identity_gaussian_geometry (h.trans le), A.matrix_identity_gaussian_geometry (PartitionPath.entropy_pairing_of_le h le).1,
    (PartitionPath.entropy_pairing_of_le h le).2]
  ring
private theorem matrix_eq_zero_gaussian_models {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I)
    (e : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') : conePairing (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) = 0 := by
  obtain ⟨g, I', hd, keep, on⟩ := KerMkEqBijectiveOfFiniteTheory.disjoint_eq_move_partition_paths h h' e
  rw [← A.matrix_identity_renaming_group g, A.move_identity g ⟨I, PartitionPath.zero_le_one_move h⟩, A.move_identity g ⟨I, PartitionPath.zero_le_one_move h'⟩, PartitionPath.move_identity_partition_path, PartitionPath.move_identity_partition_path, keep,
    A.matrix_eq_zero_gaussian_geometry (PartitionPath.zero_le_one_move h) (PartitionPath.zero_le_one_move on) hd]
theorem dist_le_real {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I) :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ≤
      √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y) := by
  rw [← A.dist_eq_sub_gaussian_geometry (le_inf h h') inf_le_left, ← A.dist_eq_sub_gaussian_geometry (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  exact dist_triangle_left _ _ _
theorem dist_eq_mul_gaussian_geometry {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = 2 * partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y - partitionEntropy I Y' := by
  rcases hc with le | ge | e
  · rw [A.dist_eq_sub_gaussian_geometry h le, inf_eq_left.2 le]
    ring
  · rw [dist_comm, A.dist_eq_sub_gaussian_geometry h' ge, inf_eq_right.2 ge]
    ring
  · rw [integrable_on_eq_ioi, A.pow_identity_gaussian_geometry h, A.pow_identity_gaussian_geometry h', A.matrix_eq_zero_gaussian_models h h' e, e]
    ring
private def SubmoduleSystemCondition (I : Finset MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) ι S
private theorem SubmoduleSystemCondition.mono {A : GaussianGeometry K} {I J : Finset MixedAlphabetIndex} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.SubmoduleSystemCondition I S) (le : I ⊆ J) : A.SubmoduleSystemCondition J S :=
  SubmoduleSystem.GeneratedBy.mono (𝒰 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) (𝒱 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.elim_condition_mono_finite le, e⟩) h
private theorem IsStepGenerated.exists_elim_inr_subring {A : GaussianGeometry K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    ∃ I, A.SubmoduleSystemCondition I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, A.SubmoduleSystemCondition I S) → (∃ I, A.SubmoduleSystemCondition I T) →
      ∃ I, A.SubmoduleSystemCondition I S ∧ A.SubmoduleSystemCondition I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
private theorem at_top_identity (prod : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (uniformMordellCountSharpEqRoot : ∀ a, A.IsStepGenerated (y.step a)) (mean : y.firstMoment = 0) : ∃ g, dist y (A.actFiltration g y) ^ 2 = 2 * radius y ^ 2 := by
  choose! J hJImpl using fun (S : A.M.Sub Unit) (hS : A.IsStepGenerated S) => hS.exists_elim_inr_subring
  obtain ⟨I', g, hd, -, hSetoidDisjointEqMove, hSdiffSubsetIdentity⟩ := KerMkEqBijectiveOfFiniteTheory.disjoint_eq_move (fin.toFinset.biUnion J)
  have on : ∀ a, A.SubmoduleSystemCondition (fin.toFinset.biUnion J) (y.step a) := fun a =>
    (hJImpl _ (uniformMordellCountSharpEqRoot a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩))
  have hcovInProof : ∀ a, A.SubmoduleSystemCondition I' ((A.actFiltration g y).step a) := fun a =>
    (A.act.hom g).matrix_ne_nat_abs (𝒰 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move hSetoidDisjointEqMove hSdiffSubsetIdentity, e ▸ A.act_step_eq_step_move g x b hx⟩) (on a)
  have zero : ∀ I a, A.SubmoduleSystemCondition I ((0 : A.M.F).step a) := fun I a => by
    rw [L2Filtration.step_eq_bot]
    split_ifs
    exacts [SubmoduleSystem.GeneratedBy.top _, SubmoduleSystem.GeneratedBy.bot _]
  have signIdentity := FiniteMassSubmoduleSystem.Indep.dist_identity_sublattice_bot_top_ici_data (prod.p_eq_zero hd) (SubmoduleSystem.submodule_system_gt _) (SubmoduleSystem.submodule_system_gt _) A.mass on (zero _)
    (zero _) hcovInProof (mean.trans L2Filtration.value_eq_zero_matrix_identity.symm)
  rw [box_eq_top, x_identity, dist_comm 0, ← radius, ← radius, ← matrix_eq_pow (A.actFiltration g y), A.matrix_identity_renaming_group, matrix_eq_pow] at signIdentity
  exact ⟨g, signIdentity.trans (two_mul _).symm⟩
theorem value_eq_zero_arithmetic_gaussian_geometry (prod : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε)
    (y : A.M.F) (h : ∀ g : renamingGroup MixedAlphabetIndex, A.actFiltration g y = y) : y.shiftByNegFirstMoment = 0 := by
  have mass : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have fix : ∀ g, A.actFiltration g y.shiftByNegFirstMoment = y.shiftByNegFirstMoment := fun g => by rw [L2Filtration.shiftByNegFirstMoment, A.nat_abs_identity_gaussian_geometry, h]
  refine iff_dist_eq_zero_dist_identity.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (value_nonneg _))
  obtain ⟨z, is_open_mem_target, fin, uniformMordellCountSharpEqRoot⟩ := Metric.dense_iff.1 (L2Filtration.dense_membership (𝒟 := {S | SubmoduleSystem.GeneratedBy A.stepSubspaces Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε / 3) (by positivity)
  have valuationIffReadGt : dist z.shiftByNegFirstMoment y.shiftByNegFirstMoment ≤ ε / 3 := (L2Filtration.dist_bound_mid_le_dist mass z y).trans (Metric.mem_ball.1 is_open_mem_target).le
  obtain ⟨g, signIdentity⟩ := A.at_top_identity prod (y := z.shiftByNegFirstMoment) (fin.subset fun _ ⟨_, e⟩ => ⟨_, e⟩)
    (fun _ => uniformMordellCountSharpEqRoot _) (L2Filtration.value_eq_zero_mid_le_dist mass z)
  have close : dist z.shiftByNegFirstMoment (A.actFiltration g z.shiftByNegFirstMoment) ≤ 2 * (ε / 3) := by
    have existsMatrixFull : dist (A.actFiltration g z.shiftByNegFirstMoment) y.shiftByNegFirstMoment = dist z.shiftByNegFirstMoment y.shiftByNegFirstMoment := by rw [← (A.isometry_in_proof_gaussian_geometry g).dist_eq z.shiftByNegFirstMoment, fix]
    linarith [dist_triangle_right z.shiftByNegFirstMoment (A.actFiltration g z.shiftByNegFirstMoment) y.shiftByNegFirstMoment]
  have small : radius z.shiftByNegFirstMoment ≤ dist z.shiftByNegFirstMoment (A.actFiltration g z.shiftByNegFirstMoment) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (radius z.shiftByNegFirstMoment)]) dist_nonneg).2
  have submoduleGaussianGeometry := dist_triangle_left y.shiftByNegFirstMoment 0 z.shiftByNegFirstMoment
  simp only [radius] at small ⊢
  linarith
end GaussianGeometry

end ArithmeticProofFramework
