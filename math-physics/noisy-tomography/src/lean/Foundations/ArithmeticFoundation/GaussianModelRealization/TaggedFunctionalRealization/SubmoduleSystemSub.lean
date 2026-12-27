-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.MonoLevel
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.IsomRelIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem SubMonoMonotoneShiftData.submodule_system_sub_tagged_functional_realization {τ : PreorderMonotoneMonotoneShiftData T} (R : τ.SubMonoMonotoneShiftData) : Nonempty τ.LamSubMonoShiftData := by
  have hO : ∀ φ, R.isomRelIdentity.finRelDistinct.subShiftPreorder φ Unit = R.idealMvPowerSeries φ := fun φ => (R.neg_neg_eq φ Unit).trans (SubmoduleSystem.Sub.n_identity _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.isomRelIdentity.finRelDistinct.subShiftPreorder p.2 Unit) = R.isomRelIdentity.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.isomRelIdentity.finRelDistinct, R.pow_dvd_ideal, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.isomRelIdentity.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.isomRelIdentity.shift_identity_shift ϑ (l, φ) _
  · rw [R.neg_neg_eq]
    exact R.integral_identity_eq_card φ v l
theorem submodule_system_sub_tagged_functional_realization : Nonempty τ.LamSubMonoShiftData := τ.mono_level.elim SubMonoMonotoneShiftData.submodule_system_sub_tagged_functional_realization
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
