-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.HsIsEmpty
public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.XContext
public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.Matrix
public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.ExistsLogLogPos
public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.ExistsUltrafilterMatrix
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MoveHcolsMatrix

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem exists_prime_functionals_of_flat_realization (C : LiouvilleFlatCertificate) (Z : FlatMassMoveMoveData C.F) : ∃ Δ, PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank Z.F) Δ := by
  refine exists_prime_functionals_of_finite_tests _ fun I E P hP => ?_
  refine exists_log_log_pos I E _ (Z.add_identity_integral_congr_ae_of_forall_eq I E) (Z.mass_sum_congr I E) P hP (matrixUltrafilterLimits C Z I E) (fun ℓ hℓ => ?_)
    (matrix_in_proof_matrix C Z P hP)
  have hp := hP ℓ hℓ
  rw [matrix_identity_ultrafilter_limits C hp Z]
  set Φ := flatVleftSingleIdentity C hp Z I E
  exact ⟨⟨Φ.hs_card, Φ.hs_le_of_tendsto_of_tendsto, Φ.hs_mono hp.ne_zero (flat_vleft_identity C hp), Φ.hs_move, Φ.hs_hx, Φ.hs_le_antisymm,
    Φ.diagonal_le_pow Z⟩, Φ.matrix_gt_hs_is_empty, Φ.le_antisymm_matrix_gt⟩

theorem mass_move_exists_prime_functionals_of_flat_realization (C : LiouvilleFlatCertificate) (Z : FlatMassMoveMoveData C.F) : HasBinaryGaussianModel :=
  let ⟨Δ, hΔ⟩ := exists_prime_functionals_of_flat_realization C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem nonempty_binary_gaussian_model_of_liouville_flat (C : LiouvilleFlatCertificate) : HasBinaryGaussianModel :=
  let ⟨Z⟩ := move_hcols_matrix C.F (C.homogeneous _ C.mem)
  mass_move_exists_prime_functionals_of_flat_realization C Z

end ArithmeticProofFramework.FlatRealization
