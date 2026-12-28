-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.FlatProdSum

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem alg_polynomial_gt {ι : Type} [Fintype ι] [DecidableEq ι] (B : LamDenseIsDenseLamData g → ι → (WeierstrassCurveSubmodule → Q) → ℚ) :
    algebraMapIdentitySumProductFormulas (fun s => ∑ i, B s i) = ∑ i : LamDenseIsDenseLamData g → ι, algebraMapIdentitySumProductFormulas fun s => B s (i s) :=
  AlgImpl.alg_polynomial_gt B
theorem sum_bound_exists_top_gt (B : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ) (x) : |(algebraMapIdentitySumProductFormulas B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  AlgImpl.sum_bound_exists_top_gt B x
theorem polynomial_bound_exists_top_gt {P : Type} (F : TensorValuation P) (B : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ) (Φ : MeasureProdCondition g → P) :
    F.val (labelledTensor (algebraMapIdentitySumProductFormulas B) (Φ ∘ lastInProof)) ≤ ∑ s, F.val (labelledTensor (B s) (Φ ∘ succCastSucc s)) :=
  AlgImpl.polynomial_bound_exists_top_gt F B Φ

variable (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ)

theorem powerset_card_identity (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    expIntegral L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * sum_mem_submodule_fin_inf L k τ M z :=
  AlgImpl.powerset_card_identity L τ hμ z
theorem alg_eq (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : WeierstrassCurveSubmodule → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : sum_mem_submodule_fin_inf L k τ M z = sum_mem_submodule_fin_inf L k τ M z' :=
  AlgImpl.alg_eq L τ M h

theorem power_series_expand {e b : ℝ} (h : ArithmeticCondition L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (MvPolynomialMatrix g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * tensorPower j (evalIdentityCutAndInteriorCoordinates g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ comapBoundZeroLeOneLe g k j A A', (integralInProof (X := fun _ _ => Fin k → Q) (fun i => elimEqMatrix L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  AlgImpl.power_series_expand h g k j A A' θ

theorem exists_top_gt [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : MvPolynomialMatrix (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : MvPolynomialMatrix a → Fin n → Q,
      tensorPower n (evalIdentityCutAndInteriorCoordinates a Q) x = tensorPower j (evalIdentityCutAndInteriorCoordinates (a * h) (Fin k → Q)) fun e => r e (x (existsTop e)) :=
  AlgImpl.exists_top_gt hn

end GridTensorNetworks

end ArithmeticProofFramework
