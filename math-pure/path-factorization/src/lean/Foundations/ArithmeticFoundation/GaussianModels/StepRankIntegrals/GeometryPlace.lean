-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GaussianGeometry
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.LocalResolutionDataNeZero
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.DepSubalgebraEndDegreeDepData
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.GrpOverStep

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

theorem ClosedSubmoduleSystem.continuous_gt_grp_over (T : ClosedSubmoduleSystem) {𝔏 : Type} [CompleteRankLattice 𝔏] (hm : totalRank 𝔏 = 1) (specialize : 𝔏 →o T.toSubmoduleSystem.Sub Unit)
    (pure : ∀ S, T.IsPure (specialize S)) (hGrpOverIdentityGeometryPlace : ∀ S, T.localRank (specialize S) = val S) :
    ∃ hMapGeometryPlace : L2Filtration 𝔏 → T.toLatticeSystem.X, Continuous hMapGeometryPlace ∧ ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale (-β) (specialize (y.step β))) (hMapGeometryPlace y).pt.1 :=
  ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.continuous_gt_grp_over ⟨hm, specialize, pure, hGrpOverIdentityGeometryPlace⟩

structure GeometryPlace (𝔏 : Type) [CompleteRankLattice 𝔏] where
  T : ClosedSubmoduleSystem
  totalRank_eq_one : totalRank 𝔏 = 1
  realize : 𝔏 →o T.toSubmoduleSystem.Sub Unit
  pure : ∀ S, T.IsPure (realize S)
  rank_realize : ∀ S, T.localRank (realize S) = val S
  B : Set T.toLatticeSystem.X
  closedConvex : IsClosedConvexNonempty B
  realizeFiltration : L2Filtration 𝔏 → T.toLatticeSystem.X
  realizeFiltration_mem : ∀ y, realizeFiltration y ∈ B
  continuous_realizeFiltration : Continuous realizeFiltration
  isLUB_realizeFiltration : ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.scale (-β) (realize (y.step β))) (realizeFiltration y).pt.1

namespace GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)
def integralIdentity (n : v.T.toLatticeSystem.X) : ℝ := v.T.toLatticeSystem.logIndex n.pt.1
def isUnitIffEval (y : L2Filtration 𝔏) : v.T.toLatticeSystem.X := v.realizeFiltration y.shiftByNegFirstMoment
def b (y : L2Filtration 𝔏) (n : v.T.toLatticeSystem.X) : ℝ := limUnderAtTop (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) n
def placeOfRealization (T : ClosedSubmoduleSystem) (hm : totalRank 𝔏 = 1) (specialize : 𝔏 →o T.toSubmoduleSystem.Sub Unit)
    (pure : ∀ S, T.IsPure (specialize S)) (hGrpOverIdentityGeometryPlace : ∀ S, T.localRank (specialize S) = val S) : GeometryPlace 𝔏 where
  T := T
  totalRank_eq_one := hm
  realize := specialize
  pure := pure
  rank_realize := hGrpOverIdentityGeometryPlace
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨L2Point.o, trivial⟩⟩
  realizeFiltration := (T.continuous_gt_grp_over hm specialize pure hGrpOverIdentityGeometryPlace).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (T.continuous_gt_grp_over hm specialize pure hGrpOverIdentityGeometryPlace).choose_spec.1
  isLUB_realizeFiltration := (T.continuous_gt_grp_over hm specialize pure hGrpOverIdentityGeometryPlace).choose_spec.2

open ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData
private def pre : v.T.ClosedMatrixIdentityGrpOverCmpData 𝔏 := ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
private theorem pre_step {y : L2Filtration 𝔏} (hy : (Set.range y.step).Finite) : v.pre.RangeStepConditionInfMemTerm y.step (v.realizeFiltration y).pt.1 :=
  v.isLUB_realizeFiltration y hy
private theorem ext_on_dense_range_eq {Y : Type} [MetricSpace Y] {f g : L2Filtration 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite → f y = g y) (y : L2Filtration 𝔏) : f y = g y :=
  congrFun (hf.ext_on L2Filtration.dense_range_in_proof hg h) y

theorem realize_top : v.realize ⊤ = v.T.o := v.pre.realize_top
theorem sub_eq_bot : v.realize ⊥ = ⊥ := v.pre.sub_eq_bot
theorem lipschitz_with_in_proof_geometry_place : LipschitzWith 1 v.realizeFiltration := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : L2Filtration 𝔏 × L2Filtration 𝔏 | dist (v.realizeFiltration p.1) (v.realizeFiltration p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.continuous_realizeFiltration.comp continuous_fst).dist (v.continuous_realizeFiltration.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (L2Filtration.dense_range_in_proof.prod L2Filtration.dense_range_in_proof (y, y'))
  exact (v.pre_step hp.1).filter_le_dist (v.pre_step hp.2) (L2Filtration.step_in_proof_of_apply hp.1) (L2Filtration.step_in_proof_of_apply hp.2)
theorem integral_identity_identity_l2_filtration (y : L2Filtration 𝔏) : v.integralIdentity (v.realizeFiltration y) = y.firstMoment :=
  ext_on_dense_range_eq (L2Point.continuous_integral_identity.comp v.continuous_realizeFiltration) L2Filtration.continuous_in_proof_bounded_step_filtrations (fun _ hz =>
    ((v.pre_step hz).integral_identity (L2Filtration.step_in_proof_of_apply hz)).trans (L2Filtration.step_in_proof_of_apply hz).add_eq_range.symm) y
theorem nat_abs_identity_geometry_place (y : L2Filtration 𝔏) (c : ℝ) : (v.realizeFiltration (y.shift c)).pt.1 = v.T.scale (-c) (v.realizeFiltration y).pt.1 := by
  have iso : Isometry (L2Point.shift c : v.T.toLatticeSystem.X → _) := Isometry.of_dist_eq (L2Point.dist_identity_l2_point c)
  have e : v.realizeFiltration (y.shift c) = (v.realizeFiltration y).shift c := by
    refine ext_on_dense_range_eq (v.continuous_realizeFiltration.comp (L2Filtration.isometry_gt_nat_abs c).continuous) (iso.continuous.comp v.continuous_realizeFiltration)
      (fun z hz => f_eq_g_cmp_pure ?_) y
    exact ((v.pre_step (L2Filtration.range_nat_abs hz c)).unique ((v.pre_step hz).finrank_eq_submodule (L2Filtration.step_in_proof_of_apply hz) c)).trans
      (shift_identity_cmp_pure c _).symm
  rw [e, L2Point.shift_identity_lub_dir, shift_identity_cmp_pure]
theorem neg_neg_pre_step_eq (y : L2Filtration 𝔏) : (v.isUnitIffEval y).pt.1 = v.T.scale y.firstMoment (v.realizeFiltration y).pt.1 := by
  rw [isUnitIffEval, L2Filtration.shiftByNegFirstMoment, nat_abs_identity_geometry_place, neg_neg]
private theorem pre_step_range_step_eq : v.realizeFiltration 0 = L2Point.o :=
  f_eq_g_cmp_pure (((v.pre_step L2Filtration.range_step_of_apply).unique step_in_proof_inf_mem_term).trans shift_neg_neg_eq.symm)
theorem integral_identity_eq : v.isUnitIffEval 0 = L2Point.o := by rw [isUnitIffEval, L2Filtration.value_eq_zero_of_apply, pre_step_range_step_eq]
theorem integral_identity_mem (y : L2Filtration 𝔏) : v.isUnitIffEval y ∈ v.B := v.realizeFiltration_mem _
theorem integral_identity_eq_zero : v.integralIdentity L2Point.o = 0 := v.T.toLatticeSystem.integral_identity_eq_zero Unit

private theorem dist_identity_geometry_place (y : L2Filtration 𝔏) : dist (v.realizeFiltration y) L2Point.o = radius y :=
  ext_on_dense_range_eq (v.continuous_realizeFiltration.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.pre_step hz).dist_identity_cmp_pure (L2Filtration.step_in_proof_of_apply hz)) y
private theorem le_antisymm_lipschitz_with_ge (y : L2Filtration 𝔏) : DistLimUnderCondition (fun ξ : ℝ≥0 => v.realizeFiltration (ξ • y)) (radius y) := fun s t => by
  refine le_antisymm ((v.lipschitz_with_in_proof_geometry_place.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, mul_comm_matrix_ge y s t]
  · have := abs_dist_sub_le (v.realizeFiltration (s • y)) (v.realizeFiltration (t • y)) L2Point.o
    rwa [dist_identity_geometry_place, dist_identity_geometry_place, valuation_identity_distance_under_scaling, valuation_identity_distance_under_scaling, ← sub_mul, abs_mul, abs_of_nonneg (value_nonneg y),
      mul_comm] at this
private theorem place_eq (ξ : ℝ≥0) (y : L2Filtration 𝔏) : v.isUnitIffEval (ξ • y) = v.realizeFiltration (ξ • y.shiftByNegFirstMoment) := by rw [isUnitIffEval, L2Filtration.eq_or_ne_field_simp_eq]
private theorem place_eq_ge (y : L2Filtration 𝔏) : DistLimUnderCondition (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) (radius y.shiftByNegFirstMoment) := by
  simp only [place_eq]
  exact v.le_antisymm_lipschitz_with_ge y.shiftByNegFirstMoment
private theorem place_ge (y : L2Filtration 𝔏) : v.isUnitIffEval ((0 : ℝ≥0) • y) = L2Point.o := by rw [RadialMetricAction.value_eq_zero_radial_metric_action, integral_identity_eq]

theorem grp_over_identity_geometry_place (y : L2Filtration 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.integralIdentity n = 0) :
    v.b y n = ∫ β, v.T.limUnderAtTopBoundedDegree (v.realize (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.shiftByNegFirstMoment.step).Finite := L2Filtration.range_nat_abs hy _
  rw [b, integral_identity_grp_over_step (P := v.pre) hy' (fun ξ => ?_) (v.place_eq_ge y) (v.place_ge y),
    ← integral_sub_right_eq_self (fun β => v.T.limUnderAtTopBoundedDegree (v.realize (y.step β)) n.pt.1) (-y.firstMoment)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [grpOverStep, show v.T.toLatticeSystem.logIndex n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [place_eq]
    exact v.pre_step (L2Filtration.range_step_bounded_step_filtrations hy' ξ)
theorem integral_identity_identity (y y' : L2Filtration 𝔏) : dist (v.isUnitIffEval y) (v.isUnitIffEval y') ≤ dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment ∧ v.integralIdentity (v.isUnitIffEval y) = 0 ∧
    DistLimUnderCondition (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) (radius y.shiftByNegFirstMoment) ∧ v.isUnitIffEval ((0 : ℝ≥0) • y) = L2Point.o ∧
    ∀ n n', v.integralIdentity n = 0 → v.integralIdentity n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment * dist n n' := by
  refine ⟨by simpa [isUnitIffEval] using v.lipschitz_with_in_proof_geometry_place.dist_le_mul y.shiftByNegFirstMoment y'.shiftByNegFirstMoment, by rw [isUnitIffEval, integral_identity_identity_l2_filtration, L2Filtration.value_eq_zero_mid_le_dist v.totalRank_eq_one],
    v.place_eq_ge y, v.place_ge y, fun n n' _ _ => ?_⟩
  refine (v.place_eq_ge y).sub_le_dist_cat0_geometry (v.place_eq_ge y') (fun t => ?_) n n'
  refine (v.lipschitz_with_in_proof_geometry_place.dist_le_mul _ _).trans_eq ?_
  rw [L2Filtration.eq_or_ne_field_simp_eq, L2Filtration.eq_or_ne_field_simp_eq, RadialMetricAction.dist_identity, NNReal.coe_one, one_mul, mul_comm]
theorem value_eq_zero_geometry_place (y : L2Filtration 𝔏) : v.b y L2Point.o = 0 := by
  rw [← v.place_ge y]
  exact lam_eq_zero fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)
theorem nat_abs_eq_mul (ξ : ℝ≥0) (c : ℝ) (y : L2Filtration 𝔏) (n) : v.b ((ξ • y).shift c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.isUnitIffEval (t • (ξ • y).shift c)) = fun t : ℝ≥0 => v.isUnitIffEval ((t * ξ) • y) := funext fun t => by
    rw [v.place_eq t, v.place_eq (t * ξ), L2Filtration.nat_abs_identity_mid_le_dist v.totalRank_eq_one, L2Filtration.eq_or_ne_field_simp_eq ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.place_eq_ge y).mul_identity_hst_tendsto_coe_at_top ξ n
theorem dist_sub_zero (y : L2Filtration 𝔏) : IsGeodesicallyConcave (v.b y) := fun n n' t ht => by
  simp only [b]
  exact dist_proj (v.place_eq_ge y) n n' t ht
theorem dist_bound_geometry_place (y : L2Filtration 𝔏) (n) : |v.b y n| ≤ radius y.shiftByNegFirstMoment * dist n L2Point.o := by
  have := (v.place_eq_ge y).sub_le_dist_hst_tendsto_coe_at_top n L2Point.o
  rwa [show limUnderAtTop (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) L2Point.o = 0 from v.value_eq_zero_geometry_place y, sub_zero] at this
theorem dist_identity_step_rank_integrals (y : L2Filtration 𝔏) : dist (v.isUnitIffEval y) L2Point.o = radius y.shiftByNegFirstMoment := v.dist_identity_geometry_place y.shiftByNegFirstMoment
theorem integral_identity_identity_geometry_place : IsClosedConvexNonempty {n ∈ v.B | v.integralIdentity n = 0} :=
  v.closedConvex.aeval_identity_cat0_geometry (L2Point.integral_identity_identity_geometry_place ⟨L2Point.o, v.integral_identity_eq_zero⟩) ⟨v.isUnitIffEval 0, v.integral_identity_mem 0, v.integral_identity_eq ▸ v.integral_identity_eq_zero⟩
theorem matrix_eq_dist (y z : L2Filtration 𝔏) : conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ v.b y (v.isUnitIffEval z) ∧ ∀ n, v.integralIdentity n = 0 →
    dist n (v.isUnitIffEval y) ^ 2 ≤ dist n L2Point.o ^ 2 + radius y.shiftByNegFirstMoment ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← tendsto_lim_under_eq_ge]
    refine le_of_tendsto_of_tendsto' ((mul_comm_matrix_ge y.shiftByNegFirstMoment).tendsto_dist z.shiftByNegFirstMoment) ((v.place_eq_ge y).tendsto_dist (v.isUnitIffEval z))
      fun t => ?_
    have short : dist (v.isUnitIffEval z) (v.isUnitIffEval (t • y)) ≤ dist z.shiftByNegFirstMoment (t • y.shiftByNegFirstMoment) := L2Filtration.eq_or_ne_field_simp_eq t y ▸ (v.integral_identity_identity z (t • y)).1
    rw [distHstTendstoCoeAtTop, distHstTendstoCoeAtTop, (mul_comm_matrix_ge y.shiftByNegFirstMoment).dist_identity_frame_pre, (v.place_eq_ge y).dist_identity_frame_pre]
    gcongr
  · intro n _
    have := (v.place_eq_ge y).dist_bound_hst_tendsto_coe_at_top n
    rwa [one_smul, place_ge] at this
theorem continuous_place_eq (g : v.T.toLatticeSystem.X → v.T.toLatticeSystem.X) (hg : Isometry g) (γ : L2Filtration 𝔏 → L2Filtration 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.shiftByNegFirstMoment = (γ y).shiftByNegFirstMoment)
    (h : ∀ y, (Set.range y.step).Finite → v.realizeFiltration (γ y) = g (v.realizeFiltration y)) (y : L2Filtration 𝔏) (n) :
    v.isUnitIffEval (γ y) = g (v.isUnitIffEval y) ∧ v.b (γ y) (g n) = v.b y n := by
  have prodEqVolume : ∀ z, v.isUnitIffEval (γ z) = g (v.isUnitIffEval z) := fun z => by
    rw [isUnitIffEval, ← hc]
    exact ext_on_dense_range_eq (v.continuous_realizeFiltration.comp hγ) (hg.continuous.comp v.continuous_realizeFiltration) h z.shiftByNegFirstMoment
  refine ⟨prodEqVolume y, ?_⟩
  simp only [b, ← hs, prodEqVolume]
  exact dist_eq_gt hg _ n
end GeometryPlace

end ArithmeticProofFramework
