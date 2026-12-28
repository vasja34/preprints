module

public import PathFactorization.Power
public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AddIdentity

/-! The scaled diagonal map and the synchronous test map coincide on the closed hull.
No continuity assumption about taking an individual cut at an atom is needed. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.IsCompleteCAT0
open Set
open scoped NNReal Classical

variable {I : Support} (B : GaussianGeometry ℚ) (T : Twin I)
  (hm : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration B.F)

theorem double_continuous : Continuous (double B T) :=
  continuous_ge.comp (continuous_const.prodMk
    (RadialMetricAction.continuous_gt.comp
      (continuous_id.prodMk (B.isometry_in_proof_gaussian_geometry T.g).continuous)))

theorem double_scale (a : ℝ≥0) (x : B.M.F) : double B T (a • x) = a • double B T x := by
  rw [double,B.subgroup_equiv_nat_abs_eq,← box_identity,double,smul_comm]

include hm in
theorem double_isometric {x y : B.M.F} (hx : Inside B I x) (hy : Inside B I y)
    (hc : x.firstMoment = y.firstMoment) :
    dist (double B T x) (double B T y) = dist x y := by
  have he : dist (double B T x) (double B T y)^2 = dist x y ^ 2 := by
    rw [double,double,dist_identity,mul_pow,half_root_sq,double_distance B hm T hx hy hc]
    ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he

abbrev Carrier (I : Support) := B.M.gen (Set.range (source B I))
abbrev inc (I : Support) := inclusion B.M (Set.range (source B I))

theorem inc_isometry (I : Support) : Isometry (inc B I) :=
  isometry_cone _ _

theorem inc_inside (x : (Carrier B I).F) : Inside B I (inc B I x) := by
  unfold Inside marksOn
  change ∀ a, (inc B I x).step a ∈ B.M.genClosure (marksOn B I) Unit
  rw [← source_range]
  exact range_eq_step.le (Set.mem_range_self x)

theorem inc_on {x : Label} (hx : x.IsFiltrationOn I) : ∃ y, inc B I y = B.F x := by
  change B.F x ∈ Set.range (inc B I)
  rw [inc,inclusion,range_eq_step,source_range]
  exact fun a => a_membership_gen_closure (.gen ⟨x,a,⟨I,hx⟩,hx,rfl⟩)

def Compatible (f : (Carrier B I).F → B.M.F) (x : (Carrier B I).F) : Prop :=
  (inc B I x).firstMoment = 0 ∧ f x = double B T (inc B I x)

def agreement (f : (Carrier B I).F → B.M.F) : Set B.M.F :=
  (inc B I) '' {x | Compatible B T f x}

variable {f : (Carrier B I).F → B.M.F}

theorem closed_agreement (hf : Isometry f) : IsClosed (agreement B T f) := by
  apply (inc_isometry B I).isClosedEmbedding.isClosedMap
  exact (isClosed_eq (L2Filtration.continuous_in_proof_bounded_step_filtrations.comp
    (inc_isometry B I).continuous) continuous_const).inter
    (isClosed_eq hf.continuous ((double_continuous B T).comp (inc_isometry B I).continuous))

theorem scaled_agreement (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    {x : B.M.F} (hx : x ∈ agreement B T f) (a : ℝ≥0) : a • x ∈ agreement B T f := by
  obtain ⟨y,⟨hy,he⟩,rfl⟩ := hx
  have hw : inc B I (a • y) = a • inc B I y := map_filtration_smul _ _ a y
  refine ⟨a • y,⟨?_,?_⟩,hw⟩
  · rw [hw,L2Filtration.mul_identity_matrix_identity,hy,mul_zero]
  · rw [hw,double_scale,hs,he]

include hm in
theorem convex_agreement (hf : Isometry f) : IsGeodesicallyConvex (agreement B T f) := by
  rintro _ ⟨x,⟨hx,h₁⟩,rfl⟩ _ ⟨y,⟨hy,h₂⟩,rfl⟩ t ht
  let z := geodesicPoint x y t
  have he : inc B I z = geodesicPoint (inc B I x) (inc B I y) t :=
    lipschitz_dist_eq_eq (inc_isometry B I) x y ht
  have hz : (inc B I z).firstMoment = 0 := by
    rw [he,to_nn_real_identity_distance_under_scaling _ _ ht,L2Filtration.dist_eval_iff_eq,
      L2Filtration.IntegralMapAemeasurableTheory.add_identity_convolution,
      L2Filtration.mul_identity_matrix_identity,L2Filtration.mul_identity_matrix_identity,
      hx,hy,mul_zero,mul_zero,zero_add]
  refine ⟨z,⟨hz,?_⟩,he⟩
  rw [show f z = _ from lipschitz_dist_eq_eq hf x y ht,h₁,h₂]
  symm
  apply p_identity ht
  · rw [double_isometric B T hm (inc_inside B x) (inc_inside B z) (hx.trans hz.symm),
      double_isometric B T hm (inc_inside B x) (inc_inside B y) (hx.trans hy.symm),
      he,dist_identity_priority_normed_add_comm_group _ _ ht]
  · rw [double_isometric B T hm (inc_inside B z) (inc_inside B y) (hz.trans hy.symm),
      double_isometric B T hm (inc_inside B x) (inc_inside B y) (hx.trans hy.symm),
      he,dist_identity_metric_space_mid_theory _ _ ht]

end PathFactorization
