-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.Transfer
import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.RangeInclusionGt
import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.RangeRenamingElimCondition
import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.FilterLeDist

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]

abbrev SubmoduleCardMatrixCondition (J submoduleSubmonoidEnd : Type) (x w : ℕ) := J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ AddSubgroupInProof x w) ⊕ Bool × J × AddSubgroupInProof x w

def CardMatrixCondition (D i : ℕ) (p : AddMonoidAlgebraData) (x w s C : ℕ) : Prop := ∀ (J submoduleSubmonoidEnd : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card submoduleSubmonoidEnd ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' dualNumber matrixCenterInvariant : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype dualNumber) (_ : Fintype matrixCenterInvariant)
    (F₁ : (SubmoduleCardMatrixCondition J submoduleSubmonoidEnd x w → F) → (A₁ → F) → SubmoduleAddMonoidAlgebraFrame) (IsOpenIsConnectedCondition : ((SubmoduleCardMatrixCondition J submoduleSubmonoidEnd x w ⊕ A₁) ⊕ A₂ → F) → SubmoduleAddMonoidAlgebraFrame)
    (r : ((SubmoduleCardMatrixCondition J submoduleSubmonoidEnd x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → dualNumber → A₁) (f₂ : Bool → dualNumber → A₂) (nm : ((SubmoduleCardMatrixCondition J submoduleSubmonoidEnd x w ⊕ A₁) ⊕ A₂ → F) → matrixCenterInvariant → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card dualNumber ≤ C * N ∧ card matrixCenterInvariant ≤ C * N * (τ + 1) ∧
    HasSubmoduleBound (C * N * (s + w)) IsOpenIsConnectedCondition ∧ (∀ z, CoeffSupportCondition i (i + 2) (IsOpenIsConnectedCondition z) ∧ idealEqLog D (IsOpenIsConnectedCondition z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, CompCondition (r · j)) ∧
    FilterExpConditionFibreNofun D i p N (C * N * w) (fun z : SubmoduleCardMatrixCondition J submoduleSubmonoidEnd x w → F => prImpl (fun j => z (.inl j)) *
      adjoinEqTop (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    FilterExpConditionFibreNofun D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (SubmoduleCardMatrixCondition J submoduleSubmonoidEnd x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => IsOpenIsConnectedCondition (Sum.elim (Sum.elim z.1 z.2) a) * prImpl (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, CutOutInWeightImpl (Sum.elim (fun _ => false) fun q : Bool × J × AddSubgroupInProof x w => q.1 == h) (b h)
        fun z : SubmoduleCardMatrixCondition J submoduleSubmonoidEnd x w → F => ∑ a₁, ∑ a₂, adjoinEqTop (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (IsOpenIsConnectedCondition (Sum.elim (Sum.elim z a₁) a₂) * prImpl (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → IsOpenIsConnectedCondition z * prImpl (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open CompValTheory in
theorem exists_val (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : AddMonoidAlgebraData) (w s : ℕ), AddSubgroupSubmoduleConditionElimComp D i p x w s →
    (∀ x' ≤ x + 1, FlipClosedCondition D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → CardMatrixCondition D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s ⟨A, r1, r2, addBound, zModCardMatrixCondition, hboundaryEq, hideal⟩ tr J submoduleSubmonoidEnd _ _ N k τ hJImpl hN hT hk hw => ?_⟩
  have q := add_le_pow_filter_le_dist (x := x)
  have c1 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  have n1 := card_le_pow (C₁ := C₁) (s := s) (x := x) (w := w) hJImpl
  have n2Impl := filter_le_dist_matching_transfer (C₁ := C₁) (s := s) (x := x) (w := w) hJImpl
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have w1Impl : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose IsOpenIsConnectedCondition t1 t2 t3Impl using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J submoduleSubmonoidEnd N k τ hJImpl hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨etaleLam⟩ := Function.Embedding.nonempty_of_card_le (α := submoduleSubmonoidEnd) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := IntermediateFieldMatrix x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (DEqAdd x) ⊕ IntermediateFieldFinInf x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have algebraMapIdentityCardMatrixCondition : RangeRenamingCutOutInWeightCondition IsOpenIsConnectedCondition (N * w / (2 * (x + 2))) := fun κ c v α => ((t3Impl κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [mvPolynomialIteFalseRify]; push_cast; ring))
  refine ⟨SubmoduleMatrixInlInr J x w, SubmoduleMatrixMatchingTransfer J (Fin (τ + C₁)) x w, IdealInlInr J x, DualNumber J x, MatrixCenterInvariant J submoduleSubmonoidEnd x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hcoordEachInl A, pImpl A IsOpenIsConnectedCondition, rangeInclusion etaleLam em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (matrixAddSubgroupInlInr q), (card_le_pow_matching_transfer hJImpl (by omega) (by omega)).trans (by gcongr), card_le_pow_card hJImpl,
    (card_le_add_matching_transfer hJImpl).trans (Nat.mul_le_mul_right _ (by omega)), (card_le_pow_filter_le_dist hJImpl hT).trans (by gcongr),
    submodule_in_proof_arg_comp (submodule_card_matching_transfer r1 t1) (n1 (by omega)), fun z => (add_le_card_range_inclusion_gt r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two n2Impl.1), range_inclusion_gt etaleLam em e, (inl_gt_inl_inr addBound zModCardMatrixCondition hboundaryEq).mono hJImpl (Nat.zero_le _),
    (elim_gt_inl_inr IsOpenIsConnectedCondition etaleLam em e zModCardMatrixCondition r2 fun κ c v => (t3Impl κ c v).1).mono ?_ n2Impl.2, range_inclusion_eq_inl etaleLam em e, fun ν =>
    ⟨_, elim_gt_intermediate_field_submodule_range_data IsOpenIsConnectedCondition etaleLam em e addBound zModCardMatrixCondition hideal algebraMapIdentityCardMatrixCondition (fun κ c v => (t3Impl κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [card_eq_add_filter_le_dist, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := card_bound_range_renaming_elim_condition etaleLam em e zModCardMatrixCondition (fun κ c v => (t3Impl κ c v).2.1) hJImpl h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end ArithmeticProofFramework.DyadicCycleBound
