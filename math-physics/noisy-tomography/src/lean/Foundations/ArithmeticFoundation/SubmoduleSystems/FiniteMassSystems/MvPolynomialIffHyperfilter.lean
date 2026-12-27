-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.MonotoneIdIInfCongr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

open RadialMetricAction
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
def L2Filtration.FilterDistCondition (𝒰 : Ultrafilter I) (x : ∀ i, L2Filtration (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε
namespace CompleteRankLattice.UltrafilterSubmoduleSystemProduct
variable (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N)
theorem iio_gt_mv_polynomial_iff_hyperfilter {x : ∀ i, L2Filtration (L i)} (h : L2Filtration.FilterDistCondition 𝒰 x) :
    IsL2Filtration fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := AemeasurableMeasurableFstTheory.int_measurable U h
open Classical in
def mvPolynomialIffHyperfilter (x : ∀ i, L2Filtration (L i)) : L2Filtration N :=
  if h : L2Filtration.FilterDistCondition 𝒰 x then L2Filtration.ofIsL2Filtration (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.iio_gt_mv_polynomial_iff_hyperfilter h) else 0
variable {x y : ∀ i, L2Filtration (L i)}
theorem step_eq_iio (h : L2Filtration.FilterDistCondition 𝒰 x) (a : ℝ) : (U.mvPolynomialIffHyperfilter x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [mvPolynomialIffHyperfilter, dite_eq_left h]
private theorem lam_gt_isomorphic (h : L2Filtration.FilterDistCondition 𝒰 x) : AemeasurableMeasurableFstTheory.StepIciData U x (U.mvPolynomialIffHyperfilter x) := ⟨h, U.step_eq_iio h⟩
private theorem limsup_enn_real_identity {z : L2Filtration N} (h : AemeasurableMeasurableFstTheory.StepIciData U x z) : L2Filtration.FilterDistCondition 𝒰 x ∧ U.mvPolynomialIffHyperfilter x = z := ⟨h.lamGt, (U.lam_gt_isomorphic h.lamGt).isomorphic_impl h⟩
theorem limsup_congr_mono_eq (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.mvPolynomialIffHyperfilter x = U.mvPolynomialIffHyperfilter y := by
  by_cases hx : L2Filtration.FilterDistCondition 𝒰 x
  · exact (U.limsup_enn_real_identity ((U.lam_gt_isomorphic hx).congr h)).2.symm
  · have hy : ¬ L2Filtration.FilterDistCondition 𝒰 y := fun hy => hx (AemeasurableMeasurableFstTheory.FilterDistCondition.congr hy (h.mono fun _ e => e.symm))
    rw [mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, dite_eq_right hx, dite_eq_right hy]
theorem tendsto_gt_lim (hx : L2Filtration.FilterDistCondition 𝒰 x) (hy : L2Filtration.FilterDistCondition 𝒰 y) :
    Tendsto (fun i => conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter y))) := (U.lam_gt_isomorphic hx).tendsto_gt_lim (U.lam_gt_isomorphic hy)
theorem tendsto_gt_dist (hx : L2Filtration.FilterDistCondition 𝒰 x) (hy : L2Filtration.FilterDistCondition 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter y))) := (U.lam_gt_isomorphic hx).tendsto_gt_dist (U.lam_gt_isomorphic hy)
theorem tendsto_gt_lam (hx : L2Filtration.FilterDistCondition 𝒰 x) : Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius (U.mvPolynomialIffHyperfilter x))) :=
  (U.lam_gt_isomorphic hx).tendsto_gt_lam
theorem tendsto_gt_lim_mv_polynomial_iff_hyperfilter (hx : L2Filtration.FilterDistCondition 𝒰 x) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 (U.mvPolynomialIffHyperfilter x).firstMoment) :=
  (U.lam_gt_isomorphic hx).tendsto_gt_lim_mv_polynomial_iff_hyperfilter
theorem _root_.ArithmeticProofFramework.L2Filtration.FilterDistCondition.low_int (A : ℝ≥0) (h : ∀ᶠ i in (𝒰 : Filter I), (x i).truncate A = x i) : L2Filtration.FilterDistCondition 𝒰 x :=
  fun _ hε => ⟨A, h.mono fun _ e => by rw [e, dist_self]; exact hε.le⟩
theorem _root_.ArithmeticProofFramework.L2Filtration.FilterDistCondition.root_filter (h : ∀ ε > 0, ∃ y, L2Filtration.FilterDistCondition 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    L2Filtration.FilterDistCondition 𝒰 x := AemeasurableMeasurableFstTheory.FilterDistCondition.root_filter h
theorem _root_.ArithmeticProofFramework.L2Filtration.FilterDistCondition.valuation_to_nn_real_coe {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {x' : ∀ i, L2Filtration (L' i)} (hx : L2Filtration.FilterDistCondition 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).rankMeasure = (x i).rankMeasure) : L2Filtration.FilterDistCondition 𝒰 x' := AemeasurableMeasurableFstTheory.FilterDistCondition.valuation_to_nn_real_coe hx h
theorem _root_.ArithmeticProofFramework.L2Filtration.FilterDistCondition.box_lim_identity {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).rankMeasure = μ) :
    L2Filtration.FilterDistCondition 𝒰 x := AemeasurableMeasurableFstTheory.FilterDistCondition.box_lim_identity h
theorem lim_identity (hx : L2Filtration.FilterDistCondition 𝒰 x) (hy : L2Filtration.FilterDistCondition 𝒰 y) :
    L2Filtration.FilterDistCondition 𝒰 (fun i => x i ⊞₂ y i) ∧ U.mvPolynomialIffHyperfilter (fun i => x i ⊞₂ y i) = U.mvPolynomialIffHyperfilter x ⊞₂ U.mvPolynomialIffHyperfilter y :=
  U.limsup_enn_real_identity ((U.lam_gt_isomorphic hx).box (U.lam_gt_isomorphic hy))
theorem lim_identity_mv_polynomial_iff_hyperfilter (hx : L2Filtration.FilterDistCondition 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    L2Filtration.FilterDistCondition 𝒰 (fun i => t i • x i) ∧ U.mvPolynomialIffHyperfilter (fun i => t i • x i) = τ • U.mvPolynomialIffHyperfilter x := U.limsup_enn_real_identity ((U.lam_gt_isomorphic hx).smul ht)
theorem nat_abs_identity_mv_polynomial_iff_hyperfilter (hx : L2Filtration.FilterDistCondition 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    L2Filtration.FilterDistCondition 𝒰 (fun i => (x i).shift (c i)) ∧
      U.mvPolynomialIffHyperfilter (fun i => (x i).shift (c i)) = (U.mvPolynomialIffHyperfilter x).shift γ := U.limsup_enn_real_identity ((U.lam_gt_isomorphic hx).nat_abs_in_proof hc)
theorem cls_identity_mv_polynomial_iff_hyperfilter (S : ∀ i, L i) :
    L2Filtration.FilterDistCondition 𝒰 (fun i => L2Filtration.ofLatticeElement (S i)) ∧ U.mvPolynomialIffHyperfilter (fun i => L2Filtration.ofLatticeElement (S i)) = L2Filtration.ofLatticeElement (U.cls S) :=
  U.limsup_enn_real_identity (.adjoin_eq_top U S)
theorem const_identity_mv_polynomial_iff_hyperfilter (c : ℝ) : L2Filtration.FilterDistCondition 𝒰 (fun i => (L2Filtration.const c : L2Filtration (L i))) ∧
    U.mvPolynomialIffHyperfilter (fun _ => L2Filtration.const c) = L2Filtration.const c := U.limsup_enn_real_identity (.const U c)
theorem lim_identity_finite_mass_systems (hx : L2Filtration.FilterDistCondition 𝒰 x) (A : ℝ≥0) : U.mvPolynomialIffHyperfilter (fun i => (x i).truncate A) = (U.mvPolynomialIffHyperfilter x).truncate A :=
  (U.limsup_enn_real_identity ((U.lam_gt_isomorphic hx).inl_condition_le_dist A)).2
theorem cls_gt {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {N' : Type u} [CompleteRankLattice N'] (U' : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hvImpl : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : L2Filtration.FilterDistCondition 𝒰 x) : L2Filtration.mapRankPreserving F hV hT (U.mvPolynomialIffHyperfilter x) = U'.mvPolynomialIffHyperfilter fun i => L2Filtration.mapRankPreserving (f i) (hvImpl i) (ht i) (x i) :=
  (U'.limsup_enn_real_identity ((U.lam_gt_isomorphic hx).isometry_of_dist_eq U' f hvImpl ht F hV hT hF)).2.symm
theorem lim_filter_gt {L₀ : Type*} [CompleteRankLattice L₀] (f : ∀ i, L₀ →o L i) (hvImpl : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : L2Filtration L₀) :
    L2Filtration.mapRankPreserving F hV hT z = U.mvPolynomialIffHyperfilter fun i => L2Filtration.mapRankPreserving (f i) (hvImpl i) (ht i) z :=
  (U.limsup_enn_real_identity (.key_mv_polynomial f hvImpl ht F hV hT hF z)).2.symm
theorem filter_eq_lim (C : ℝ) (_h : ∀ i, totalRank (L i) ≤ C) : ∃ lim : (∀ i, L2Filtration (L i)) → L2Filtration N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε) →
      conePairing (lim x) (lim y) = ultralimit 𝒰 (fun i => conePairing (x i) (y i)) ∧ lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.mvPolynomialIffHyperfilter, fun x y h => ?_⟩
  have hx : L2Filtration.FilterDistCondition 𝒰 x := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.1
  have hy : L2Filtration.FilterDistCondition 𝒰 y := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.2
  exact ⟨(sub_eq_zero_abs_nonpos_iff_gt (U.tendsto_gt_lim hx hy)).symm, (U.lim_identity hx hy).2, U.step_eq_iio hx⟩
end CompleteRankLattice.UltrafilterSubmoduleSystemProduct

end ArithmeticProofFramework
