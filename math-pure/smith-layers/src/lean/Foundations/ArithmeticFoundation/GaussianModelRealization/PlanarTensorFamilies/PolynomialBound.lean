-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Telescope
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.LogHeightLeLog
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuous_gt_polynomial (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → EuclideanPlane) :
    Continuous fun q => F.val (labelledTensor S (elimResidualByPow q y)) :=
  continuousOn_univ.1 ((convex_on_gt_polynomial F S y).continuousOn isOpen_univ)

private theorem affine_map_mem_segment (o b : EuclideanPlane) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem polynomial_bound_planar_tensor_families (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : MatrixAlgCondition G T u c)
    (y : V → EuclideanPlane) (b : EuclideanPlane) :
    F.val (labelledTensor T y) + (F.g (elimResidualByPow b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (labelledTensor (sMul T u c) (elimResidualByPow b y)) := by
  let pt : ℝ → EuclideanPlane := AffineMap.lineMap (y u) b
  have hptImpl : Continuous pt := AffineMap.lineMap_continuous
  have total := sub_bound_telescope (𝔲 := fun t => F.val (labelledTensor (sMul T u c) (elimResidualByPow (pt t) y)))
    (h := fun t => F.g (elimResidualByPow (pt t) y) * Real.log (Fintype.card I)) ((continuous_gt_polynomial F _ y).comp hptImpl)
    ((((continuous_gt_polynomial F _ y).comp hptImpl).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine polynomial_identity_planar_tensor_families F hG h0 (affine_map_mem_segment _ _ (by linarith) (by linarith) (by linarith))
        (affine_map_mem_segment _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (elimResidualByPow (y u) y) = F.g y := F.le_antisymm_log_eq <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have setoidInProof := polynomial_bound_labelled_tensor T u c F.toTensorValuation y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
