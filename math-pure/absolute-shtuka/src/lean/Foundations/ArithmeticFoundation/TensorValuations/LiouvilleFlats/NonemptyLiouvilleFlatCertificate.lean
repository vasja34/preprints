-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.GetIntegral
public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.MemConst
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.VleftIdentity

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

theorem DyadicCycleLowerBound.nonempty_liouville_flat_certificate (h : DyadicCycleLowerBound) : Nonempty LiouvilleFlatCertificate :=
  FlatConditionFlatAndLiouvilleCertificate.flat_condition h.max_condition_mem_univ.finsupp_eq_add

end ArithmeticProofFramework
