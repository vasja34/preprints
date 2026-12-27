-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)
noncomputable section

lemma unfold_finsupp_le {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : SubmoduleAddMonoidAlgebraFrame) : idealEqLog D' w ≤ idealEqLog D w := by
  unfold idealEqLog Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have : (0 : ℝ) < D := by exact_mod_cast h0
  gcongr
lemma ConstVarSaturationData.norm_le_single {D D' i : ℕ} {p : AddMonoidAlgebraData} {I : Prop} {g : ThreeSymbols → SubmoduleAddMonoidAlgebraFrame} (H : ConstVarSaturationData D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    ConstVarSaturationData D' i p I g := ⟨H.ep_impl, H.sum, H.small, H.pole, H.div, fun s => (unfold_finsupp_le h0 h _).trans (H.norm s)⟩

end
end ArithmeticProofFramework.DyadicCycleBound
