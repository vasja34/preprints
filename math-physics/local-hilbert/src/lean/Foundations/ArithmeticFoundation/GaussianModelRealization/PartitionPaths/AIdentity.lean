-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.RenamingGroup
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.MvPolynomialIffMatrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SdiffDisjointDisjointSdiffTheory

universe u

variable {X : Type} [MetricSpace X] [IsCompleteCAT0 X] [MulAction (renamingGroup MixedAlphabetIndex) X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X]

abbrev aIdentityPartitionPaths (X : Type) [MulAction (renamingGroup MixedAlphabetIndex) X] (Z : SamplePartition MixedAlphabetIndex) : Set X := MulAction.fixedPoints (adjoinLeSubmodule Z) X

omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
private theorem mul_action_iff {H : Subgroup (renamingGroup MixedAlphabetIndex)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
private theorem mul_action_inclusion {H H' : Subgroup (renamingGroup MixedAlphabetIndex)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mul_action_iff.2 fun g hg => mul_action_iff.1 hp g (h hg)

private theorem mul_action_fixed_points_a_identity (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (H : Subgroup (renamingGroup MixedAlphabetIndex)) :
    IsClosedConvexNonempty (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  mul_action_fixed_points (h.imp fun _ hp g => hp g.1)

private theorem proj_identity_private {K K' : Set X} (hK : IsClosedConvexNonempty K) (g : renamingGroup MixedAlphabetIndex) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (proj_identity_cat0_geometry (isometry_smul X g) hK p).symm

private theorem proj_identity_a_identity (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) {H : Subgroup (renamingGroup MixedAlphabetIndex)}
    {s : renamingGroup MixedAlphabetIndex} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← proj_identity_private (K' := MulAction.fixedPoints H X) (mul_action_fixed_points_a_identity h H) s, hp]
  intro y
  refine mul_action_iff.trans (.trans (forall₂_congr fun g hg => ?_) mul_action_iff.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [IsCompleteCAT0 X] in
private theorem dist_bound_partition_paths {g s : renamingGroup MixedAlphabetIndex} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have is_open_mem_target : dist (s • q) q ≤ 2 * dist q'' q := by
    have triImpl := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at triImpl
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have triImpl := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at triImpl
  linarith

private theorem proj_mem_a_identity_a_identity (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) {I I' : Finset MixedAlphabetIndex} {p : X}
    (hp : p ∈ aIdentityPartitionPaths X (coordinatePartition I')) :
    proj (⋂ S, MulAction.fixedPoints (mvPolynomialIffMatrix I I' S) X) p ∈ aIdentityPartitionPaths X (coordinatePartition (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (mvPolynomialIffMatrix I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => mul_action_fixed_points_a_identity h (mvPolynomialIffMatrix I I' S)
  have lim := tendsto_gt_proj cc (fun _ _ le => mul_action_inclusion (monotone_in_proof_mv_polynomial_iff_matrix le)) ne p
  have mem := Set.mem_iInter.1 (proj_membership (IsClosedConvexNonempty.mem_i_inter cc ne) p)
  refine mul_action_iff.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, comapBound, comm, S', conj⟩ := s_mem_valuation_bound S hg
  exact dist_bound_partition_paths (mul_action_iff.1 (mem S') _ conj) (proj_identity_a_identity h comm (mul_action_iff.1 hp s comapBound))

theorem proj_identity_partition_paths (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty)
    (I I' : Finset MixedAlphabetIndex) (p : X) (hp : p ∈ MulAction.fixedPoints (adjoinLeSubmodule (coordinatePartition I')) X) :
    proj (MulAction.fixedPoints (adjoinLeSubmodule (coordinatePartition I)) X) p =
      proj (MulAction.fixedPoints (adjoinLeSubmodule (coordinatePartition (I ∩ I'))) X) p := by
  have small : aIdentityPartitionPaths X (coordinatePartition (I ∩ I')) ⊆ aIdentityPartitionPaths X (coordinatePartition I) :=
    mul_action_inclusion (renaming_le (valuation_bound_bound Finset.inter_subset_left))
  have largeImpl : aIdentityPartitionPaths X (coordinatePartition I) ⊆ ⋂ S, MulAction.fixedPoints (mvPolynomialIffMatrix I I' S) X :=
    Set.subset_iInter fun S => mul_action_inclusion (valuation_bound_bound_mv_polynomial_iff_matrix S)
  have cc := IsClosedConvexNonempty.mem_i_inter (fun S => mul_action_fixed_points_a_identity h (mvPolynomialIffMatrix I I' S)) ((mul_action_fixed_points_a_identity h _).ne.mono largeImpl)
  have mem := proj_mem_a_identity_a_identity (I := I) h hp
  rw [proj_identity_univ_eq_proj (mul_action_fixed_points_a_identity h _) cc largeImpl (small mem),
    proj_identity_univ_eq_proj (mul_action_fixed_points_a_identity h _) cc (small.trans largeImpl) mem]
theorem a_identity_partition_paths (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (Z : SamplePartition MixedAlphabetIndex) : IsClosedConvexNonempty (aIdentityPartitionPaths X Z) :=
  mul_action_fixed_points_a_identity h _
omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
theorem a_identity_inclusion {Z Z' : SamplePartition MixedAlphabetIndex} (h : Z ≤ Z') : aIdentityPartitionPaths X Z' ⊆ aIdentityPartitionPaths X Z := mul_action_inclusion (renaming_le h)
omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
theorem a_identity_eq_mul_action : aIdentityPartitionPaths X (coordinatePartition ∅) = MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem a_identity_identity_a_identity (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (I I' : Finset MixedAlphabetIndex) :
    aIdentityPartitionPaths X (coordinatePartition I) ∩ aIdentityPartitionPaths X (coordinatePartition I') = aIdentityPartitionPaths X (coordinatePartition (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (a_identity_inclusion (valuation_bound_bound Finset.inter_subset_left)) (a_identity_inclusion (valuation_bound_bound Finset.inter_subset_right)))
  rw [← proj_eq_x (a_identity_partition_paths h _) hp.1, proj_identity_partition_paths h I I' p hp.2]
  exact proj_membership (a_identity_partition_paths h _) p
theorem dist_bound_a_identity (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (I I' : Finset MixedAlphabetIndex) (p : X) :
    dist p (proj (aIdentityPartitionPaths X (coordinatePartition (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (aIdentityPartitionPaths X (coordinatePartition I)) p) ^ 2 + dist p (proj (aIdentityPartitionPaths X (coordinatePartition I')) p) ^ 2 :=
  dist_bound_coordinate_partition (K := fun I => aIdentityPartitionPaths X (coordinatePartition I))
    ⟨fun _ => a_identity_partition_paths h _, a_identity_identity_a_identity h,
      fun S T y hy => (proj_identity_partition_paths h S T y hy).symm ▸ proj_membership (a_identity_partition_paths h _) y⟩ p I I'
theorem dist_le_r_a_identity (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (Z : SamplePartition MixedAlphabetIndex) (p : X) (r : ℝ)
    (hr : ∀ g ∈ adjoinLeSubmodule Z, dist (g • p) p ≤ r) : dist p (proj (aIdentityPartitionPaths X Z) p) ≤ r := by
  have : IsIsometricSMul (adjoinLeSubmodule Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := dist_le_r (G := adjoinLeSubmodule Z) p r fun g => hr g.1 g.2
  exact (dist_bound_univ_eq_proj (a_identity_partition_paths h Z) p hy).trans (dist_comm y p ▸ hd)

end ArithmeticProofFramework
