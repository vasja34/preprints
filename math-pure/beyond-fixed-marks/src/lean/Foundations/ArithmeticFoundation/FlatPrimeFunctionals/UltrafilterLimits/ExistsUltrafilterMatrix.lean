-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.ValueEqZero
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.Rename

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem FlatMassMoveMoveData.add_identity_integral_congr_ae_of_forall_eq {F : Flat} (Z : FlatMassMoveMoveData F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    IsAdmissibleLocalCondition I E (integratedColumnRank Z.F) := fun s s' hs hs' => ArithmeticProofFramework.add_identity_integral_congr_ae_of_forall_eq Z.mass _ Z.F s s' hs hs'

theorem FlatMassMoveMoveData.mass_sum_congr {F : Flat} (Z : FlatMassMoveMoveData F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    LocalWittVectorCondition I E (integratedColumnRank Z.F) := fun x β hx => by
  refine (dite_eq_left_of_fintype_gt Z.F _).trans ((matrix_eq_sum_integral_congr_ae_of_forall_eq Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [DensLeOneAbsLeMaxAbsAbsTheory.value_eq_zero_ultrafilter_limits Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem exists_prime_functionals_of_finite_tests (J : ColumnFunctional BinaryIndex)
    (h : ∀ (I : Finset BinaryIndex) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → ColumnFunctional BinaryIndex,
      (∀ ℓ ∈ P, MonoTriPrimeUltrafilterData I E (Δ ℓ) J ℓ ∧ IsAdmissibleLocalCondition I E (Δ ℓ) ∧ LocalWittVectorCondition I E (Δ ℓ)) ∧ IsAdmissibleLocalConditionUltrafilterFlat I E J P Δ) :
    ∃ Δ, PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration J Δ := by
  let U : Ultrafilter (Finset BinaryIndex × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have mLeNExistsUltrafilterMatrix : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : DensLeOneAbsLeMaxAbsAbsTheory.NamesFilterLevelsValidData U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (mLeNExistsUltrafilterMatrix (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (mLeNExistsUltrafilterMatrix (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ dataAt star using fun a : Finset BinaryIndex × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, DensLeOneAbsLeMaxAbsAbsTheory.matrix_gt_rename ex (fun ℓ hℓ => (mLeNExistsUltrafilterMatrix (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) dataAt star⟩

end ArithmeticProofFramework.FlatRealization
