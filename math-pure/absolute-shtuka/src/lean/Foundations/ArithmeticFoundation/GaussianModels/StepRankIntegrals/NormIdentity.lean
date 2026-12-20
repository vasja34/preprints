-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.CoordLeWithZero
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralEqZero
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.Isomorphic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open IsCompleteCAT0

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : ColumnFunctional N}

theorem ClosedSubmoduleSystem.rel_identity_norm_identity (T : ClosedSubmoduleSystem) (F G : T.X) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = (T.rel F.pt.1 (T.scale (-r) G.pt.1)).toReal := by
  rw [ClosedSubmoduleSystem.rel_identity_unit_translation F.pt.2 (ClosedSubmoduleSystem.h_s_tendsto_mem _ G.pt.2), L2Point.shiftedRelativeRank, RealValuedLattice.rel_eq_sub_directed_partial_sups, T.scale_eq_shift_neg, neg_neg]
  rfl

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f) (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f) {x x' : PartitionPath N} {I : Finset N}
include hf hp

theorem rel_identity_partition_path (hx : Q x) (hx' : Q x') (h : PartitionPath.OnCommonChain I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale (-ϑ) (R.U x'))).toReal = gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ := by
  rw [R.rel_eq_enn_real_enn_real hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem dist_identity_filtration_step_cardinality (hx : Q x) (hx' : Q x') (h : PartitionPath.OnCommonChain I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = PartitionPath.entropyProfileDist I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianPositivePart 1 r) := by
  have comm : PartitionPath.entropyProfileDist I x' x = PartitionPath.entropyProfileDist I x x' := by simp only [PartitionPath.entropyProfileDist, sub_sq_comm]
  have hd : 0 ≤ PartitionPath.entropyProfileDist I x x' := Real.sqrt_nonneg _
  simp only [L2Point.dist_eq_ioi, ClosedSubmoduleSystem.rel_identity_norm_identity, e, e', R.rel_identity_partition_path hf hp hx hx' h, R.rel_identity_partition_path hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, ioi_identity_integral_eq_zero hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem rel_eq_norm (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.scale c (R.U x)) (R.T.scale φ R.T.o)).toReal = gaussianPositivePart x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.valuation_bound_eq_norm, ← R.rel_identity_partition_path hf hp hx hQ.zero hI.aeval_iff_partition_path_norm,
    ← ClosedSubmoduleSystem.rel_eq_enn_real c (R.mem x hx) (R.T.scale_mem_C _ _ ho), ← ClosedSubmoduleSystem.single_eq_mul _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem plus_trans_le_eq (hx : Q x) {ξ finiteIndexInProof : ℝ} (h₀ : 0 < finiteIndexInProof) (le : finiteIndexInProof ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.dilate ξ)) (e' : n'.pt.1 = R.U (x.dilate finiteIndexInProof)) : n' = geodesicPoint L2Point.o n (finiteIndexInProof / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have zModNormIdentity : (L2Point.o : R.T.X).pt.1 = R.U PartitionPath.zero := (SubmoduleSystem.Sub.n_identity _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.dilate η)),
      dist L2Point.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianPositivePart 1 r) := fun hη _ em => by
    rw [dist_comm, R.dist_identity_filtration_step_cardinality hf hp (hQ.scale hx hη) hQ.zero (hI.dilate_of_pos hη).aeval_iff_partition_path_norm em zModNormIdentity,
      (hI.dilate_of_pos hη).valuation_bound_eq_norm, (hQ.plus hx).eval_iff_eq_norm hη]
  refine p_identity ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.dist_identity_filtration_step_cardinality hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.eval_iff_partition_path_norm h₀ hξ) e' e, hI.valuation_bound_eq_norm_partition_path_norm h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem eval_iff_bound_norm_identity (hx : Q x) {ξ finiteIndexInProof : ℝ} (h₀ : 0 < finiteIndexInProof) (le : finiteIndexInProof ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.scale (ξ * β) (R.U (x.dilate ξ)) ≤ R.T.scale (finiteIndexInProof * β) (R.U (x.dilate finiteIndexInProof)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.integral_identity_identity_coord_le_with_zero hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (L2Point.is_lub_gt_shift L2Point.o n (τ := finiteIndexInProof / ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.plus_trans_le_eq hQ hf hp hx h₀ le e e'] at term
  have mvPolynomialPolynomialInrBoundBound := (ShiftLattice.shift (-(finiteIndexInProof * β))).monotone term
  rw [OrderIso.map_inf, ← ShiftLattice.shift_add, ← ShiftLattice.shift_add,
    show -(finiteIndexInProof * β) + finiteIndexInProof / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(finiteIndexInProof * β) + -(1 - finiteIndexInProof / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring, ShiftLattice.shift_eq_a] at mvPolynomialPolynomialInrBoundBound
  rw [← e, ← e', R.T.scale_eq_shift_neg, R.T.scale_eq_shift_neg, ← SubmoduleSystem.Sub.n_identity R.T.o]
  exact mvPolynomialPolynomialInrBoundBound

theorem norm_identity_step_rank_integrals (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.normLeN (R.T.o ⊓ R.T.scale c (R.U x)) φ = gaussianPositivePart x.norm (c - φ) - gaussianPositivePart x.norm c := by
  have e := ClosedSubmoduleSystem.rel_identity_isomorphic (R.T.scale_mem_C c _ (R.mem x hx)) hφ
  have e₀ := R.rel_eq_norm hQ hf hp hx c 0
  rw [ClosedSubmoduleSystem.s_identity (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [SubmoduleSystem.Sub.n_identity, R.rel_eq_norm hQ hf hp hx, e₀] at e
end ClosedSubUZeroData

end ArithmeticProofFramework
