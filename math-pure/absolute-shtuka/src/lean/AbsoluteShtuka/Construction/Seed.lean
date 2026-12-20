module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound
public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.ExistsPrimeFunctionalsOfFlatRealization
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.TendstoGtDist
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.LimValid
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.InlMemInr
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.DoubleModel
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.ExistsUltrafilterFilter
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.MassRep

@[expose] public section


/- Foundational inputs (see Foundations/NOTICE).
   Use the finite-coordinate model directly, without the HasBinaryGaussianModel interface. -/
noncomputable section
namespace AbsoluteShtuka.Construction
open ArithmeticProofFramework ArithmeticProofFramework.FlatRealization Filter Topology
open scoped NNReal ENNReal BigOperators

def coordinates : LiouvilleFlatCertificate := Classical.choice DyadicCycleBound.dyadic_cycle_lower_bound.nonempty_liouville_flat_certificate

def initial (c : LiouvilleFlatCertificate) : GaussianSeedModel BinaryIndex :=
  let z := Classical.choice (move_hcols_matrix c.F (c.homogeneous _ c.mem))
  let h := exists_prime_functionals_of_flat_realization c z
  { M := z.M, mass := z.mass, F := z.F, move := z.move
    normal := z.normal, add := z.add, prod := z.prod
    Δ := h.choose, primeDefectAxioms := h.choose_spec }

def expand (m : GaussianSeedModel BinaryIndex) : GaussianSeedModel MixedAlphabetIndex where
  M := m.M
  mass := m.mass
  F := CongrDistLimUnderTheory.limitingFiltration m
  move := CongrDistLimUnderTheory.move_step_rank m
  normal := CongrDistLimUnderTheory.hx_law m
  add := CongrDistLimUnderTheory.tendsto_nhds_unique_hx_eq m
  prod := CongrDistLimUnderTheory.step_pull m
  Δ l := CongrDistLimUnderTheory.limitingFunctional (m.Δ l)
  primeDefectAxioms := CongrDistLimUnderTheory.lim_prime_gt m

def liftLimit (m : GaussianSeedModel MixedAlphabetIndex) : RepresentedGaussianModel :=
  let J : ColumnFunctional MixedAlphabetIndex := m.exists_at_top_tendsto.choose
  let Δ : ℕ → ColumnFunctional MixedAlphabetIndex := m.exists_at_top_tendsto.choose_spec.choose
  let lim : m.IsAdmissibleSubringCondition J := m.exists_at_top_tendsto.choose_spec.choose_spec.1
  let law := m.exists_at_top_tendsto.choose_spec.choose_spec.2
  let repr := law.exists_integral_model aeval_iff_imp_map
  let cert := repr.choose_spec.choose_spec
  { J, Δ, M := repr.choose, F := repr.choose_spec.choose
    model := law, rep := cert.1, gen := cert.2
    prod := lim.inl_mem_inr law cert.1, add := lim.add law cert.1
    lift := lim.lift law cert.1, dist_lift := lim.distance_of_lift law cert.1 }

def normalLimit (P : RepresentedGaussianModel) : PowerInvariantGaussianModel :=
  let W := exists_ultrafilter_filter.choose
  let hw := exists_ultrafilter_filter.choose_spec
  let u := hyperfilter ℕ
  let hu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let limit := P.exists_matrix_model W u
  let J : ColumnFunctional MixedAlphabetIndex := limit.choose
  let Δ : ℕ → ColumnFunctional MixedAlphabetIndex := limit.choose_spec.choose
  let h : P.IsAdmissibleTendstoCondition W u J Δ := limit.choose_spec.choose_spec
  let law := h.uniform_mordell_count_sharp_iff_root hu hw.1
  let repr := law.exists_integral_model aeval_iff_imp_map
  let cert := repr.choose_spec.choose_spec
  let power := hw.2 P u J Δ hu h
  { J, Δ, M := repr.choose, F := repr.choose_spec.choose
    model := law, rep := cert.1, gen := cert.2
    prod := h.inl_mem_inr hu hw.1 cert.1, add := h.add hu hw.1 cert.1
    lift := h.lift hu hw.1 cert.1, dist_lift := h.distance_of_lift hu hw.1 cert.1
    normal := h.sub_eq_submodule_system hu hw.1 cert.1, powerInvariant_J := power.1, powerInvariant_prime := power.2 }

def seed : PowerInvariantGaussianModel := normalLimit (liftLimit (expand (initial coordinates)))
def gaussian : GaussianGeometry ℚ := seed.massRep

#print axioms coordinates
#print axioms seed
#print axioms gaussian
end AbsoluteShtuka.Construction
