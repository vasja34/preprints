-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelEqENNReal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem value_nonneg_mono_level (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  PreorderWithTopTheory.value_nonneg_mono_level τ φ v l

theorem mono_level : Nonempty τ.SubMonoMonotoneShiftData := by
  classical
  choose M U mono level using fun p : Finset T × ℕ => PreorderWithTopTheory.rel_eq_enn_real_finite_mass_submodule_system τ p.1 p.2
  let 𝒰 : Ultrafilter (Finset T × ℕ) := Ultrafilter.of atTop
  have final : ∀ p, ∀ᶠ q in (𝒰 : Filter (Finset T × ℕ)), p ≤ q := fun p =>
    Ultrafilter.of_le atTop (eventually_ge_atTop p)
  obtain ⟨N, ψ, -, lim⟩ := FiniteMassSubmoduleSystem.surjective_gt_rel 𝒰 (fun p => (M p).toMeasuredSubmoduleSystem)
    ⟨fun n => {p | n ≤ p.2}, fun n => (final (∅, n)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_self _ (Set.mem_iInter.1 hp (p.2 + 1))⟩
  refine ⟨⟨N, fun l => ψ.app Unit (SubmoduleSystem.productSubmodulesSub fun p => U p l),
    fun l l' h => ψ.mono (SubmoduleSystem.iff_sub_iff_sub.2 fun p => mono p h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← PreorderWithTopTheory.app_identity_rel_eq_enn_real, ← ψ.app_identity_measured_systems, PreorderWithTopTheory.a_identity_app_identity_gt_rel_eq_enn_real, PreorderWithTopTheory.a_identity_app_identity_gt]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [final (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), ⌈φ⌉₊)] with p hp
  refine (level p φ ((Nat.le_ceil φ).trans (Nat.cast_le.2 hp.2)) v l (hp.1 ?_) fun i => hp.1 ?_).symm <;> simp
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
