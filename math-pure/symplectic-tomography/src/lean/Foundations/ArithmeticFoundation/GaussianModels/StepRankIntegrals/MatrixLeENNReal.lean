-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.Local
public import ArithmeticFoundation.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.HpurePure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

theorem PowerInvariantGaussianModel.matrix_le_enn_real (Z : PowerInvariantGaussianModel) (D : ∀ ℓ : Nat.Primes, Z.LocalImpl ℓ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.massRep.stepSubspaces) (h0 : S 0 = BinaryForms.piSubspace U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ SubmoduleSystem.Sub.columnImage (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, IsRowAllocation (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FiniteMassSubmoduleSystem.rank (U j)) fun i : Fin n => FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (D ℓ).R.T.rel ((D ℓ).specializationData.specialize (S (i + 1)))
        ((D ℓ).specializationData.specialize (S i) ⊔ SubmoduleSystem.Sub.columnImage (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (logWeightPlusEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx e using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext e
  have h : SupCommLeSupOfLeLeftTheory.MatrixSubStepIntervalIntegralData (fun j => Z.F (x j)) b v S := ⟨h0.trans (SupCommLeSupOfLeLeftTheory.support_monomial_eq_matrix_matrix_unfold _), hS, hn⟩
  obtain ⟨w, hw, le⟩ := SupCommLeSupOfLeLeftTheory.e_nn_real_bound_matrix (A := Finset Nat.Primes × Set.Ioi (0 : ℝ))
    (h.elim_eq_card_is_disjoint_from_centers Z.rep.mass).le
    (fun a => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) * SupCommLeSupOfLeLeftTheory.relGrpOverHpurePure (D ℓ) v S a.2)
    fun a ε hε => SupCommLeSupOfLeLeftTheory.e_nn_real_bound_step_rank_integrals hx h a.2.2 D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun P => le_of_tendsto (tendsto_finsetSum P fun ℓ _ =>
    ENNReal.Tendsto.const_mul (SupCommLeSupOfLeLeftTheory.tendsto_gt_hpure_pure (D ℓ)) (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with ϑ hValuePosLimConstAddLe using le (P, ⟨ϑ, hValuePosLimConstAddLe⟩)

end ArithmeticProofFramework
