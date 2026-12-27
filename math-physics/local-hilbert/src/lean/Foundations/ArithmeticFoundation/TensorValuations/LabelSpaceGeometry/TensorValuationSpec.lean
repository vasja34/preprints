-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ComapSubmodule
public import TensorFoundation.TensorValuationMetrics.CommIcc

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    ValuationSubringInProof.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.value_nonneg_label_space_geometry y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.expComapSubmodule y (F.g y + 1), F.g y + 1, id,
    F.exp_in_proof_comap_submodule y (by linarith) h0, h0, ?_⟩
  ext u v
  rw [id, id, F.exp_identity_comap_submodule y h0, mul_div_cancel₀ _ h0.ne']

theorem dist_bound_power_estimates {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 :=
  CatIsMaxOnIffTheory.MatrixMvPolynomialMatrixZeroLocus.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr ⟨h₁, h₂⟩ 3

theorem dist_bound_mul_mem_of_real (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  have := ValuationSubringInProof.pow_bound_in_proof_comm_prod_sum (F.spec ![a, b, c, e]) 0 1 2 3
  rw [F.or_comm_eq b c, F.or_comm_eq e a]
  exact this

end TensorValuation

end ArithmeticProofFramework
