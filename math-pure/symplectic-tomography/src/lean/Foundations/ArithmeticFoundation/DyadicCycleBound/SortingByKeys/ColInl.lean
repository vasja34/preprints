-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.BoxEmpty
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.Submodule
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.IsAlgebraicIntermediateField
import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.InrInlCondition
import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.BitCol

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

theorem inl_strict_bound_col_inl (J submoduleSubmonoidEnd Kg : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kg] (σ η : ℕ) (hJImpl : card J ≤ 2 ^ σ) (hη : η ≤ σ) :
    ∃ col : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J × Fin η → F,
      SubmoduleCard (10 ^ 12 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 5) col ∧ ∀ c, RangeRenaming (fun j k => c (j, .inl k)) →
        (∀ i j, InlInrCondition (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η :=
  let ⟨col, inlGt, h⟩ := GalIsDedekindDomainTheory.inl_strict_bound (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kg := Kg) hJImpl η
  ⟨col, GalIsDedekindDomainTheory.submodule_in_proof_submodule_system inlGt (GalIsDedekindDomainTheory.pow_bound_in_proof_bit_col hη), h⟩

theorem card_in_proof_sorting_by_keys (T η : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv]
    (hJImpl : card J ≤ 2 ^ (2 * η)) :
    SubmoduleCardConditionBoxEmpty (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card submoduleSubmonoidEnd + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card submoduleSubmonoidEnd + η + 1)) (submoduleSparseCompaction (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleSparseCompaction (Q := Q × Bool × BinaryVector η) (J := Fin 3 × BinaryVector η) (submoduleSubmonoidEnd := Fin η) (Kv := Kv)) :=
  MinInfDistCondition.card_submodule_is_algebraic_intermediate_field inl_strict_bound_col_inl T η Q J submoduleSubmonoidEnd Kv hJImpl

theorem card_in_proof_col_inl (T N : ℕ) (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hJImpl : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card submoduleSubmonoidEnd + T) ^ 8 ≤ 2 ^ T) :
    SubmoduleCardConditionBoxEmpty (100 * N * (card Kv + (card submoduleSubmonoidEnd + T) ^ 12)) (N * (card submoduleSubmonoidEnd + T) ^ 10) (100 * N * (card Kv + card submoduleSubmonoidEnd + T))
      (submoduleBoth (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleSparseCompaction (Q := Fin 3) (J := Fin (16 * N)) (submoduleSubmonoidEnd := Fin T) (Kv := Kv)) :=
  MinInfDistCondition.card_in_proof_inr_inl_condition inl_strict_bound_col_inl T N J submoduleSubmonoidEnd Kv hT hJImpl h1 h2

end
end ArithmeticProofFramework.DyadicCycleBound
