module

public import PathFactorization.Dyadic

/-! The two-test law extends to the closed cone generated on any original block.
Its proof uses the rational copy and independent product identities. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.IsCompleteCAT0
open MeasureTheory Set L2Filtration
open scoped NNReal Classical

variable {L : Type*} [CompleteRankLattice L]

theorem fixed_pair (hm : totalRank L = 1) {x y : L2Filtration L}
    (hx : x.firstMoment = 0) (hy : y.firstMoment = 0) (h : Stable (jointRankMeasure x y)) :
    GaussianPair x y := by
  have := is_probability_measure_in_proof_matrix_eq_univ hm x y
  have h₂ : MemLp id 2 (jointRankMeasure x y) :=
    memLp_prod_iff.2 ⟨mem_lp_gt_measure _ _,mem_lp_gt_measure_l2_filtrations _ _⟩
  have h₀ : ∫ z, z ∂jointRankMeasure x y = 0 := by
    rw [← Prod.mk_zero_zero, ← hx]
    nth_rw 2 [hx]
    rw [← hy, measure_identity_first_moment x y, measure_identity_model x y,
      ← integral_pair (integrable_gt_prod_identity _ _) (integrable_gt_measure_matrix_identity _ _)]
  obtain ⟨p,q,r,he⟩ := gaussian_of_stable h h₂ h₀
  refine ⟨p,q,r,fun a b => ?_⟩
  rw [← joint_rank_measure_ici_prod_ici,he,real_identity_measure_eq_prod]

variable {I : Support} (B : GaussianGeometry ℚ) (T : Twin I)
  (hm : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration B.F)

theorem synchronized :
    ∃ f : (Carrier B I).F → B.M.F, Isometry f ∧
      (∀ (a : ℝ≥0) x, f (a • x) = a • f x) ∧
      (∀ x y, jointRankMeasure (f x) (f y) = jointRankMeasure x y) ∧
      original B I ⊆ agreement B T f := by
  obtain ⟨f,hf,_,hs,hg,ht⟩ := transfer_flags B.M (source B I) (copied B T)
    (original_top B I) (copied_top B T) (synchronous B T)
  refine ⟨f,hf,hs,hg,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := inc_on B hx
  refine ⟨y,⟨?_,?_⟩,hy⟩
  · rw [hy]
    exact (B.norm_identity ⟨_,hx⟩).1
  rw [hy]
  apply L2Filtration.ext
  funext a
  exact ht y a (some (⟨x,hx⟩,a)) (congrArg (fun z : B.M.F => z.step a) hy)

include hm in
theorem agreement_pair {f : (Carrier B I).F → B.M.F}
    (hg : ∀ x y, jointRankMeasure (f x) (f y) = jointRankMeasure x y)
    {x y : B.M.F} (hx : x ∈ agreement B T f) (hy : y ∈ agreement B T f) :
    GaussianPair x y := by
  obtain ⟨u,⟨hu,he⟩,rfl⟩ := hx
  obtain ⟨v,⟨hv,hf⟩,rfl⟩ := hy
  refine fixed_pair (L:=B.M.Sub Unit) B.mass hu hv ?_
  have hi : jointRankMeasure (inc B I u) (inc B I v) = jointRankMeasure u v :=
    rank_map (M:=Carrier B I) (N:=B.M) _ gen_in_proof_gen_closure u v
  have hd := hg u v
  rw [he,hf,double,double,pos_nn_real_gt half_root_pos.ne',
    convolution B hm T (inc_inside B u) (inc_inside B v)] at hd
  exact hi.trans hd.symm

variable {ι : Type*} [Nonempty ι] {v : ι → B.M.F}

include hm in
theorem from_original (hv : ∀ i, v i ∈ original B I) :
    GaussianPair (direction v) (direction v) ∧
    ∀ z ∈ original B I, GaussianPair (direction v) z := by
  obtain ⟨T⟩ := twin_exists I
  obtain ⟨f,hf,hs,hg,ht⟩ := synchronized B T
  have h := hull_subset v (closed_agreement B T hf) (convex_agreement B T hm hf)
    (fun i => ht (hv i))
  have he : direction v ∈ agreement B T f :=
    scaled_agreement B T hs (h (proj_membership (hull_properties v) 0)) _
  exact ⟨agreement_pair B T hm hg he he,fun _ hz => agreement_pair B T hm hg he (ht hz)⟩

include hm in
theorem measured_reference (hv : ∀ i, v i ∈ original B I) (hu : ∀ i, radius (v i) = 1) :
    Reference v :=
  let h := from_original B hm hv
  ⟨hu,B.mass,h.1,fun i => h.2 _ (hv i)⟩

end PathFactorization
