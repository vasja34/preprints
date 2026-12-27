-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.AddSubmonoid
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.Below
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.MonoHs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

open AddSubmonoidBddBelowTheory in
theorem exists_log_log_pos (I : Finset BinaryIndex) (E : Finset ℝ) (J : ColumnFunctional BinaryIndex) (haddImpl : IsAdmissibleLocalCondition I E J)
    (hdiag : LocalWittVectorCondition I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → ColumnFunctional BinaryIndex)
    (hq : ∀ ℓ ∈ P, MonoTriPrimeUltrafilterData I E (q ℓ) J ℓ ∧ IsAdmissibleLocalConditionUltrafilterLimits I E (q ℓ) ∧ IsAdmissibleLocalConditionDecidableEq I E (q ℓ)) (hstar : IsAdmissibleLocalConditionUltrafilterFlat I E J P q) :
    ∃ Δ : ℕ → ColumnFunctional BinaryIndex, (∀ ℓ ∈ P, MonoTriPrimeUltrafilterData I E (Δ ℓ) J ℓ ∧ IsAdmissibleLocalCondition I E (Δ ℓ) ∧ LocalWittVectorCondition I E (Δ ℓ)) ∧
      IsAdmissibleLocalConditionUltrafilterFlat I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, MatrixIsAdmissibleCondition I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have torsionPoints : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → PartitionPath BinaryIndex} (hx : ∀ j, LocalImpl I E (x j)) (β : ρ → ℝ),
      (AddSubmonoidBddBelowTheory.idealInclusion (is_admissible_in_proof hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        addSubmonoidBelow haddImpl hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (FilteredColumnSystem.identitySystem x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨is_admissible_in_proof hx β⟩, rfl, hW ▸ below_witt_vector hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (is_admissible_in_proof hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := sum_bound_hsub (B := addSubmonoidBelow haddImpl hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => quotientOutInProof (q ℓ))
    (fun ℓ a b => a.adjoin_eq_top fun hs => b.adjoin_eq_top fun ht => by
      rw [ideal_inclusion_identity_s_valid, quotient_out_identity (hmono ℓ), quotient_out_identity (hmono ℓ), quotient_out_identity (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.adjoin_eq_top fun hs => by
      rw [ideal_inclusion_identity_s_valid, quotient_out_identity (hmono ℓ), quotient_out_identity (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.adjoin_eq_top fun hs => by
      obtain ⟨x, β, hx, h⟩ := AddSubmonoidBddBelowTheory.tendsto_bound_mono_hs hs
      exact ⟨_, _, (torsionPoints hx β).1, fun ℓ => (quotient_out_identity (hmono ℓ) _).trans_le ((torsionPoints hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (r_le_log.1 hstar _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [quotient_out_identity (hmono ℓ)])
  let D' : ℕ → MvPolynomialSubringCondition I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => matrixSValid (D' ℓ), fun ℓ hℓ => ?_, r_le_log.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨mono_hs_ultrafilter_limits (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, hs_beta_reduce _, fun x β hx => ?_⟩
    refine (matrix_eq_ideal_inclusion _ (is_admissible_in_proof hx β)).trans (r_identity_add_submonoid hw (fun ℓ => ?_) (hB _ (torsionPoints hx β).1) _)
    rw [← matrix_eq_ideal_inclusion (D ℓ) (is_admissible_in_proof hx β)]
    exact (ideal_inclusion_zero_add_le (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (is_admissible_in_proof hx β)).trans ((torsionPoints hx β).2 ℓ)
  · refine (hB (AddSubmonoidBddBelowTheory.idealInclusion hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, matrix_eq_ideal_inclusion _ hs]

end ArithmeticProofFramework.FlatRealization
